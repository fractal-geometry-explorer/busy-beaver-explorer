# 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---

bbchallenge id 103424, one of the six-state holdouts (group G06: one side of the tape stops growing, the other grows
like a square root). Whether it halts from blank tape is open. It runs a Collatz-like map M -> about 8M/3 on the
length of a block of ones, with a small stack of blocks (the *tail*) beside it that the residue M mod 3 pushes,
pops and edits; it halts only if the tail ever takes one of a few shapes containing two adjacent blocks `0 1 1`.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RE |
| B | 1LC | 0RA |
| C | 1LA | 1LD |
| D | 1LC | 1LF |
| E | 0LC | 0LB |
| F | 1LE | --- |

## What it does

A *phase* starts at

```
PS(M, T) = 0^inf  F> 0 1^M  T  0^inf          T = 0 1^t1 0 1^t2 ... (the tail, written [t1, t2, ...])
```

From blank tape the phases start at steps 36, 226, 1,430, 9,562, ... with M = 9, 27, 75, 203, 545, 1457, 3889,
10365 (tail [6]), 27659, 73761 (step 1.19·10^9).

Within a phase (all proved in `lean/Rules.lean`):

- `start`: five ones become a wall `(10)^5` at the left end;
- `round`: each round trip of the head eats three more ones and adds four pairs to the wall (6k + 39 steps for a
  wall of k pairs; inside it the gap `00` runs left through the wall, `gap_left`). So the wall grows to about 4M/3
  pairs and the phase costs about 4M²/3 steps: the square-root growth on the left;
- at the end (0, 1 or 2 ones left, M mod 3) the head meets the tail, does something to it, and state C runs left
  turning every `10` of the wall into `11` (`unwall`): the next phase has M' = 8M/3 + c ones.

On the empty tail and the tail [6] this is proved for whole phases, for every M (`lean/Phase.lean`):

| M mod 3 | tail [] | tail [6] |
|---|---|---|
| 2 | M' = (8M + 11)/3, tail [] (`phase_e0`) | M' = (8M + 29)/3, tail [] (`phase_s0`) |
| 0 | M' = (8M + 9)/3, tail [] (`phase_e1`) | M' = (8M + 57)/3, tail [] (`phase_s1`) |
| 1 | M' = (8M − 17)/3, tail [6] (`phase_e2`) | M' = (8M − 5)/3, tail [1, 1, 3] (`phase_s2`) |

For other tails `py/phases.py` gets the phase by running the machine on three small M of the same residue and
extrapolating linearly (checked: slope 8/3, same tail). The tail changes by simple rules, with r = M mod 3 and the
tail written as some 1s, then a first longer block t, then the rest:

- r = 2: pop: the first block is removed ([1, 3] -> [3], [5, 2] -> [2], [] -> []);
- r = 1: the first block t >= 3 after the leading 1s becomes 1, 1, t − 3 (so it is counted down by threes, pushing
  pairs of 1s); an all-ones tail of length L becomes [2L + 6]; a first block 2 makes a new block in front
  ([1^j, 2] -> [2j + 4, 6]);
- r = 0: by the first block t mod 3: t = 1 (also a leading 1) clears the tail to [] or [6]; t = 0 pops two blocks;
  t = 2 pops it and counts the next block down like r = 1 ([2, 6] -> [1, 1, 3]).

It halts exactly in a few of these tail cases: (tail, r) = ([2, 2], 1), ([1, 2, 2], 1), ([2, 2, 1], 1),
([2, 2, 2], 0 or 1), ([5, 2, 2], 0), ([8, 2, 2], 0) among the tails of up to three blocks of 1 to 8.

## Status

**Open.** It halts if and only if the phase map, iterated from PS(9, []), reaches a halting (tail, residue). That
needs the tail to build a stack with two adjacent blocks 2, which takes a long run of specific residues M mod 3:

- iterated from blank tape, 30,000 phases have no halt (`py/phases.py 30000`, a few minutes; M then has about
  12,800 digits, so this is far beyond 10^25000 steps). The tail stays small: at most 26 cells, at most 9 blocks.
- with the residues free (any sequence), a halting tail is reachable: a best-first search (`py/tails.py`) finds a
  path of 108 phases from [] to ([1, 2, 2], 1), and 108 is the fewest (`py/tailodds.py`, breadth first). So no
  invariant of the tail alone excludes halting.
- with the residues taken as independent and uniform (a heuristic model), 3·10^6 random phases (300 runs of
  10,000 from [], `py/tails.py`) had no halt.

So the question is Collatz-like: whether the residues of M mod 3 along the orbit of M -> 8M/3 + c ever line up in
the pattern that builds a halting tail. No method is known for this kind of question.

**8 December 2026:** the phase map is now defined for every tail (`phiG`, `lean/MapG.lean`), and
`halts_iff` (kernel) says the machine halts if and only if the orbit of `phiG` from PS(9, []) reaches `halt`.
**9 December 2026:** with no condition: the local run at the end of a phase is now computed on blocks and proved
to end for every tail (`lean/ModelRun.lean`), so `phiG` never fails. The 3·10^8 phases computed (`py/deep.py`)
reach no halt. The same holds for the three holdouts with this table.
**9 December 2026, later:** `lean/Adic.lean` (kernel): the orbit is a 3-adic object, the halting starts are dense
(`dense9`: every finite stretch of the orbit of PS(9, []) is shared by a halting orbit, so no computation can show
non-halting), and the random-residue model is exact for random 3-adic starts. Its hazard has converged to
1.19·10^-38 per phase, and the four orbits match the model in every statistic over 3·10^8 phases (section "What
exactly is open" below). Open, and out of reach either way.

## Proved in Lean

- `lean/Rules.lean` (generated by `lean/rules.py`): `start`, `round`, `gap_left`, `unwall`, and the ends of a phase
  `end_e0`, `end_e1`, `end_e2` (empty tail) and `end_s0`, `end_s1`, `end_s2` (tail [6]).
- `lean/Phase.lean` (by hand): `rounds` (j rounds, by induction), and the whole phases `phase_e0`, `phase_e1`,
  `phase_e2`, `phase_s0`, `phase_s1`, `phase_s2` for every j (M = 3j + 5, 3j + 6, 3j + 7).
- `lean/TailRules.lean` (generated by `lean/tailrules.py`), `lean/TailPhase.lean`, `lean/Map.lean`, `lean/Twins.lean`
  (by hand): the ends of a phase for whole families of tails, the phase map `phi`, `not_halts_of_covered`, and the
  same for the three holdouts with this table (section below).
- `lean/LocalRules.lean` (generated by `lean/localrules.py`), `lean/ModelRules.lean` (generated by
  `lean/modelrules.py`), `lean/ModelRun.lean`, `lean/MapG.lean` (by hand): the phase map `phiG` for every tail (the
  local run of the tail region where `phi` has no rule, computed on blocks and proved to end) and the halts-iff
  `halts_iff`, with no condition, also for the three holdouts with this table (section below, 8 and 9 December
  2026).
- `lean/Adic.lean` (by hand, 9 December 2026): `phiG_shift`, `orbG_shift` (the orbit is 3-adic), `steer`,
  `halts_A` (an explicit 171-bit start that halts after 108 phases), `dense`, `dense9` (every finite stretch of the
  orbit of PS(9, []) is shared by a halting orbit).
- `lean/Blank.lean` (generated): the halting configurations (`step_none_iff`, F reading 1) and no halt in the first
  10^7 steps.

The end with tail [6] and M = 0 mod 3 runs three passes over the wall; its generated proof needs a higher
heartbeat limit, which `rules.py` sets for `Rules.lean`.

### The phase map for every tail but one shape (21 November 2026)

A tail is a list of blocks, `enc [u0, u1, ...] = 0 1^u0 0 1^u1 ... 0^inf`. After the rounds the tape is
`DW(k, 1^m T) = 0^inf D> 0 1 (10)^k 1^m T` with m = 0, 1 or 2 ones left over, and:

| left over | tail | the next phase start | rule |
|---|---|---|---|
| m = 0 | `[]` | PS(2k + 7, []) | `end_e0` |
| m = 0 | `u :: R` | PS(2k + 7 + u, R): the first block joins the ones | `pop` |
| m = 1 | `[]` | PS(2k + 9, []) | `end_e1` |
| m = 1 | `u :: R` | `(10)^k 1 0 = (10)^(k+1)`: the rounds go on with the block u, wall k + 1 | `d_merge` |
| m = 2 | `1^j` (j blocks `0 1`), then the end or an empty block | PS(2k + 3, [2j + 6]) | `end_e2`, `ones2` |
| m = 2 | `1^j`, an empty block, then `y :: R` | PS(2k + 3, (2j + 6 + y) :: R) | `zero2` |
| m = 2 | `1^j`, then `x :: R` with x >= 3 | PS(2k + 7, 1^(j+2) ++ (x - 3) :: R) | `push2` |
| m = 2 | `1^j 2`, the last block | PS(2k + 3, [2j + 2, 6]) (j >= 1), PS(2k + 1, [4, 1, 1, 1]) (j = 0) | `two2`, `two0` |
| m = 2 | `1^j 2 :: R`, R not empty | not covered | |

Every rule holds for all k, j, u, x, y and every tape R (`lean/TailRules.lean`, generated by `lean/tailrules.py`
with `tools/deepmind/dmproof.py`; written with one `rep` per block in `lean/TailPhase.lean`). `lean/Map.lean`
assembles them into the phase map `phi` on (M, list of blocks), `none` on the uncovered shape, and proves
`phi_sound` (each step of `phi` is a run of the machine) and

    not_halts_of_covered : (∀ n, ∃ s, orbit phi (9, []) n = some s) → ¬ HaltsFromBlank

So **if the orbit of `phi` from PS(9, []) never meets the uncovered shape, the machine does not halt** (kernel; only
`propext` and `Quot.sound`). Every halt of the machine is inside the uncovered shape (no covered case halts: the
covered rules all end at a phase start), and the halting tails found so far ([2, 2], [1, 2, 2], ...) are of that
shape. The condition itself is not proved: `py/phimap.py` checks `phi` against the plain machine on all 12,288 pairs
(M in 30..32, tails of up to 4 blocks of 0..7), 11,525 covered and equal, 763 uncovered (37 of those halt), and finds
that the orbit stays covered and equals `phase` of `py/phases.py` for 30,000 phases. (With the rule of 7 December
below: 12,010 covered and equal, 278 uncovered, the same 37 halting.)

**The same table elsewhere.** 1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA, 1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---
and 1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD--- are this table mirrored with the states renamed, started in states F,
C and B. `lean/Twins.lean` copies their tables, proves the correspondence (`halts17454_iff`, `halts58362_iff`,
`halts104936_iff`, with `TM.halts_of_map` and `TM.mirrorCfg`), and that those runs reach PS(11, [6]), PS(15, []) and
PS(5, []) (steps 108, 92, 15); `not_halts_from` then gives the same conditional reduction for each
(`not_halts17454`, `not_halts58362`, `not_halts104936`). Their orbits stay covered for 30,000 phases too
(`py/phimap.py`), and they are four different orbits.

### The orbits leave the old covered set; one more rule (7 December 2026)

Iterated further (`py/phimap.py 1000000`), the four orbits of this table met the uncovered shape: this machine at
phase 471,729 (tail [1, 1, 2, 6], M with 667,518 bits), the start-F, start-C and start-B runs at phases 193,492,
362,033 and 150,833, each time a tail `1^j 2 6` with two ones left over. None of these phases halts: the machine goes
on to the tail [2j + 6, 1, 1, 3]. So the board condition "the orbit stays covered" was false as stated, but only
because `phi` lacked a rule. The rule holds in general and is now proved:

- `twopush` (`lean/TailRules.lean`, generated by `lean/tailrules.py`) and `d_twopush` (`lean/TailPhase.lean`): two
  ones left over, a tail `(0 1)^j 0 1 1` and then a block of t + 3 ones and any tape R: the next phase is
  PS(2k + 3, [2j + 6, 1, 1, t] ++ R), for all k, j, t, R;
- `phi` (`lean/Map.lean`) now maps `1^j 2 y R` with y >= 3 by it, and `end2r_sound`, `phi_sound`,
  `not_halts_of_covered` and the twins' `not_halts_from` go through unchanged in form (kernel; `propext`,
  `Quot.sound`). The uncovered shape shrinks to a block `0 1 1` followed by a block of 0, 1 or 2 ones.

With the new rule all four orbits stay covered for 10^6 phases (M then has about 1.4 million bits), and `phi` agrees
with `phase` on every phase that uses `d_twopush`.

**Exact odds in the random-residue model** (`py/tailodds.py`, item 48 of leads-50-20261207). With the residues
(M - 5) mod 3 independent and uniform, the tails form a Markov chain; it is back at the empty tail after 1.64
phases on average. Building every tail reachable from [] with at most B cells and solving the chain exactly:

| bound B | tails | halt per phase | uncovered phase per phase (new `phi`) | the same with the old `phi` |
|---|---|---|---|---|
| 20 | 750 | 1.7·10^-40 | 8.9·10^-9 | 2.1·10^-6 |
| 30 | 52,225 | 1.1·10^-38 | 3.0·10^-8 | 2.9·10^-6 |

Transitions past the bound count as returns to [], so these are lower bounds and still grow with B; the breadth-first
distances confirm that 108 phases is the fewest from [] to a halt within either bound (the halting classes are the
tails [2, 2] and [1, 2, 2] with two ones left over), and 19 phases the fewest to an uncovered phase with the new
`phi` (14 with the old one, which is why the orbits met it near 2·10^5 phases, as the model's 2·10^-6 predicts).

What this says: a halt has hazard about 10^-38 per phase in the model. A phase multiplies the step count by about
(8/3)^2 ≈ 7, so 100 times more compute is about 2.4 phases: a hunt has odds of about 10^-38. The machine
halts with probability 1 in the model, but only after about 10^38 phases, about 10^(8.5·10^37) steps: probably
halts, out of reach. The remaining uncovered shapes come up about once in 3·10^7 phases, so the conditional
reduction will need the rest of that shape (blocks 0, 1 or 2 after a `0 1 1`) closed as well before it can carry a
proof; with those closed (every uncovered phase that does not halt), it would become a halts-iff for an arithmetic
orbit, and the entry belongs in the orbit tier of the board.

### The phase map for every tail, and the halts-iff (8 December 2026)

**Why the last shape is not one rule.** Two ones left over, a block `0 1 1` and then a block of 0, 1 or 2 ones: there
the head sweeps right over every block of one or two ones (`A> 0 1 -> 1 0 A>`, `A> 0 1 1 0 -> 1 1 0 A> 0`) to the
first other block, and on the way back runs sub-phases inside the tail: rounds against the ones it has just
written, gaps running left through the tokens `10`, and at each `110` an excursion to the right whose length is not
bounded (`py/localrun.py`, and the exploration scripts in the project files under
`1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/coverage/`). The outcome depends on the whole word of blocks after the
`0 1 1`, so the shape splits into infinitely many cases and no finite list of block rules closes it.

**What holds for every tail.** After the rounds, with two ones left over, the head crosses the wall once to the
right (`sweepB`: `0^inf D> 0 1 (10)^k X` reaches `0^inf 1 1 (01)^(k+2) B> X` for every X), then works on the tail
and on at most the last four pairs of the wall, and leaves them to the left in state C, after which one pass turns
the wall into ones (`unwallC`: `0^inf 1 1 (01)^n 0 C> 1 R` reaches `0^inf F> 0 1^(2n+4) R`). Checked on every tail
of up to 6 blocks of 0..5 and 262,144 tails of the open shape: every run ends this way or halts, within 331 steps.
So the end of a phase is one rule for every tail: run the middle part on a finite list of cells.

- `lean/LocalRules.lean` (generated by `lean/localrules.py`): `sweepB` and `unwallC`, for all k, n and tapes.
- `lean/ModelRules.lean` (generated by `lean/modelrules.py`, each rule proved by `tools/deepmind/dmproof.py`) and
  `lean/ModelRun.lean` (by hand, 9 December 2026; since 10 December its model half, up to `## Termination`, is what
  `tools/py/evmodel.py` writes from the table `lean/model_spec.py`): the local run on blocks. An *event* `(q, t, l, Y)` is the head
  in state q on `1^l` followed by the tail Y, with a token `1 0` (t = 1) or `1 0 1` (t = 2) on its left; it lasts
  until the head is back on the token's first cell. The local run is the event `(B, 2, 2, T)` and then three
  events on the wall's `1 0` tokens. `ev fuel q t l Y` computes the outcome of an event with eleven block rules
  (`C,1,l -> C,l+2`, `E,2,l+7 -> D,3,[1,1,1,l]`, ...) and three recursive ones: `(B, 2, 1)` and `(B, 2, 2)` run an
  inner event `(B, 2, Y0)` on the tail after the first block, then an event on the token they left; `(E, 2, 5)`
  runs `(B, 2, 1)`, an event on a `1 0` token and two single-cell steps. `ev_sound`: every outcome `ev` returns is a run of the
  machine (or a halt), for every tape on the left. `ev_total`: with fuel `4 * size + 4` the event `(B, 2, 2, T)`
  always has an outcome, and it is a halt or an exit in C (2 or at least 4 ones), D (3), E (5 or at least 7) or F.
  The proof is one induction on the fuel: the recursive rules decrease `4 * size + rank`, and the outcomes of
  each kind of event bound the size of what they leave (`O1`, `O2`, `OE`: at most 5 cells more than the input,
  7 for exits in F), so the event that follows is smaller again or one of the eleven block rules. So the three
  wall events end in C or halt (`wall3`): the local run never exits the wall in A or B.
- `lean/MapG.lean` (by hand): `localEnd k T` is that run (`localEnd_ok`: the next phase start or a halt, for every
  k and tape; `localEnd_ne_fail`). `phiG` is `phi` where that is defined and the local run elsewhere: the next
  phase start (`phiG_ps`, a run of the machine), `halt` (`phiG_halt`, the machine halts), or `fail`, which never
  happens from a phase start with at least five ones (`orbG_ne_fail`). Then `orbG`, the orbit, and
  **`halts_iff`**:

      halts_iff : HaltsFromBlank ↔ ∃ n, orbG (9, []) n = .halt

  and `halts17454_iff_orbit`, `halts58362_iff_orbit`, `halts104936_iff_orbit` for the three holdouts with this
  table (from PS(11, [6]), PS(15, []), PS(5, [])). Axioms `propext`, `Classical.choice`, `Quot.sound`; kernel only.
  Until 9 December `localEnd` ran the cells with the checked window simulator `TM.MR.lrun` and a fuel of 10^6
  steps, and `halts_iff` needed the condition that no local run along the orbit fails. `#eval` of `phiG` in Lean
  agrees with `py/phig.py` (the cell-level run) on 3,000 random (M, tail) pairs, and `orbG (9, [])` gives the phase
  starts of the run from blank tape.

**Deep runs** (`py/deep.py`, results in `py/deep_3e8.json`, longrun jobs `*-phiG-deep`). Each phase is
M -> (8M + c)/3 with c and the next tail depending only on (M mod 3, tail), and the residues of n phases depend
only on M mod 3^n, so n phases compose to M -> (8^n M + C)/3^n, computed recursively on the low base-3 digits
(gmpy2); 3·10^8 phases take about 10 minutes per orbit (`py/phimap.py` needed 20 minutes for 10^6). Every table
entry is `phiG` at a small M, checked against the plain machine. All four orbits run 3·10^8 phases with no halt
and no failed local run; M then has 424,511,254 bits (the run is past 10^(2.5·10^8) steps). The old `phi` is
undefined at 8, 9, 8 and 13 of those phases (first at phase 42,416,675 for this machine, 36,894,998 for
1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA, 35,795,532 for 1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---, 25,915,143 for
1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---), every time a tail `1^j 2 1 1 3` with two ones left over, which the
local run takes to PS(2k + 3, [2j + 6, 1, 1, 1, 1]). The tail stays at most 41 cells and 16 blocks.

**Extended to 3·10^9 phases (14 December 2026).** `py/deep2.py` continues the four orbits from the 3·10^8
checkpoints to 3·10^9 phases, results in `py/deep_3e9.json`. It keeps only M mod 3^(3·10^9 − phase), which by
`orbG_shift` (`lean/Adic.lean`) is all the later phases depend on, so the stored number stops growing at about
2.2·10^9 bits and shrinks to nothing at the target. (The run cannot be continued past 3·10^9 for the same reason.)
On 2·10^6 phases from the 3·10^8 checkpoint it agrees with `py/deep.py` on the full M: same tail, same statistics.
None of the four orbits halts or meets a failed local run. The old `phi` is undefined at 101 phases of this orbit
(99, 101 and 81 for the twins), always a tail `1^j 2 1 1 3` and once `1^8 2 1 1 1 1` (two ones fewer), all run by
the checked local run. The tail stays at most 45 cells and 19 blocks. Each orbit took about 1.5 hours on one core.
This is 10 times the earlier depth. 100 times was the target in the brainstorm list, but the stored number would
peak at about 5 GB per orbit, too big to checkpoint. With the model's hazard of 1.19·10^-38 per phase (below), the
chance that any of the four orbits halts in these 2.7·10^9 phases each was about 10^-28, so the run is a consistency check, not a hunt with odds.

### What exactly is open: the base-3 digits of 9 (9 December 2026)

`lean/Adic.lean` (by hand, kernel) takes the halts-iff one step further and shows what kind of question is left.

- `phiG_shift`: PS(M + 3t, T) goes to the same tail as PS(M, T) (or halts exactly when it does), with 8t more ones.
  So the next tail depends only on the tail and M mod 3, and M' = (8M + c)/3 with c depending only on (M mod 3,
  tail). `orbG_shift`: n phases from M + 3^n t follow the orbit from M exactly, ending with 8^n t more ones; the
  first n phases depend only on M mod 3^n.
- `steer`: if some phase start with tail T halts after L phases, then for every M ≥ 5 and every c not divisible by
  3 some M + c t halts after L phases (the residue of each phase can be chosen in turn, because 8 is invertible
  mod 3).
- `halts_A`: PS(A0, []) halts after 108 phases, for the explicit 171-bit number
  A0 = 1975700577069254261393123959451562008800234946348086 (the kernel evaluates the orbit with `decide`, a few
  seconds). `exists_halt`: from every tail some phase start halts.
- **`dense`**: for every phase start (M₀, T₀) with M₀ ≥ 5 and every n, some M ≡ M₀ (mod 3^n) has a halting orbit;
  `dense9` is the case PS(9, []). The three twins (PS(11, [6]), PS(15, []), PS(5, [])) are covered by `dense` too.

So the halting set is a dense open set of 3-adic integers, and the 3·10^8 phases computed (which use only M mod
3^(3·10^8)) are shared by infinitely many halting orbits. **No computation of the orbit can show non-halting;** a
proof would need a property of the whole base-3 expansion of the orbit of 9, a question of the same kind as the
Collatz problem (or the Antihydra cryptid). A halt, on the other hand, could be found by computation, but only by
running the orbit to the halting phase.

**How far that is.** Because M' = (8M + c)/3 is a bijection between M mod 3^(n+1) and M' mod 3^n for each residue,
a Haar-random 3-adic M has independent, uniform residues: the random-residue model is exact for random starts,
and the question is only whether 9 is typical. In that model (`py/orbitstats.py odds B`, every tail reachable from []
with at most B cells, solved exactly with a sparse LU):

| bound B | tails | halt per excursion | hazard per phase | excursions leaving the bound |
|---|---|---|---|---|
| 28 | 26,466 | 1.710·10^-38 | 1.043·10^-38 | 4.1·10^-6 |
| 32 | 90,679 | 1.922·10^-38 | 1.172·10^-38 | 3.7·10^-7 |
| 36 | 675,429 | 1.954·10^-38 | 1.192·10^-38 | 5.6·10^-8 |
| 40 | 3,542,002 | 1.956·10^-38 | 1.193·10^-38 | 1.2·10^-9 |

The hazard has converged: **1.19·10^-38 per phase**, so in the model the orbit halts after about 8.4·10^37 phases
(with probability 1, so almost every 3-adic start halts), when M has about 1.2·10^38 bits and the machine has run
about 10^(7·10^37) steps. An excursion from the empty tail lasts 1.639 phases on average; a halt needs one of at
least 108 phases (chance 1.2·10^-21 per excursion), and even then only about one in 10^17 such excursions halts.

**Is the orbit of 9 typical?** The four orbits of this table were run for 3·10^8 phases each with the block-level
map (`py/orbitstats.py orbit ORB N`, 20 minutes each; an independent implementation from `py/deep.py`, and it ends
in the same state, tail [1, 1, 11] with M of 424,511,254 bits). Results in `py/orbitstats_3e8.json`:

| orbit | M mod 3 = 0 / 1 / 2 | mean excursion (model 1.63940) | longest excursion | distinct tails | visits vs model, 25 commonest tails + rest (χ², 25 dof) |
|---|---|---|---|---|---|
| PS(9, []) | 0.333333 / 0.333335 / 0.333332 | 1.63942 | 45 | 485 | 11.8 |
| PS(11, [6]) | 0.333371 / 0.333279 / 0.333350 | 1.63921 | 38 | 497 | 41.2 |
| PS(15, []) | 0.333344 / 0.333357 / 0.333299 | 1.63950 | 40 | 482 | 16.6 |
| PS(5, []) | 0.333299 / 0.333296 / 0.333404 | 1.63936 | 41 | 507 | 39.0 |

The visit frequencies of every common tail agree with the model's stationary distribution to 4 or 5 digits (the
χ² treats visits as independent; they are correlated within an excursion, which inflates it, so values up to about
40 are no evidence against the model). The excursion lengths match too: more than 20 phases 3.4·10^-5 (model
3.43·10^-5), more than 30 phases 4.5·10^-7 (model 4.6·10^-7); the model expects about one excursion over 40 phases
in 1.8·10^8, and the longest seen are 38 to 45. Nothing distinguishes the orbits from random 3-adic starts.

**What is left, exactly:** whether the residue word ((M_n − 5) mod 3) of the orbit of PS(9, []) ever drives the
tail automaton (the rules of `phiG` with M large; `step` in `py/orbitstats.py`) into a halting tail. Every finite
prefix of that word is compatible with both answers (`dense9`); the model says yes, after about 10^38 phases, far
beyond any computation (a phase multiplies the run time by about 7, so 100 times more compute buys about 2.4
phases). Neither a halt nor a proof of non-halting is in reach with known methods.

### Leaps over 2^d phases (27 December 2026)

`lean/Leap.lean` (kernel): by `orbG_shift`, 3^n z more ones at a phase start give 8^n z more after n phases, with the same
tails. So `leap` makes 2^d phases by splitting the counter as `y + 3^n z`, with n half of the phases, and working on y
only (`leap_spec`). The time needed grows about in step with the number of digits. With the time of the rounds
(`rounds_time`: j rounds take at least 12 j^2 steps) the four machines of this table get

> **no halt in the first 10^114,345,000 steps** (`long103424`, `long17454`, `long58362`, `long104936` in
> `lean/LeapRun.lean`; 2^27 = 134,217,728 phases each).

**No halt in the first 10^27880 steps by Lean's kernel alone (27 December 2026).** The kernel runs 32,768 phases of the counter, by the leaps of `Leap.lean`. About 20 seconds, 3.5 GB. (`time_kernel103424`, `lean/LongKernel.lean`)

That evaluation is `native_decide`, which trusts the compiler (`lean/check_big.sh`, about seven minutes for the four). It
bounds the halting time and decides nothing: a halt is expected only after about 10^38 phases.

## Computed (not proved)

- `py/tails.py` (about ten minutes): the free-residue search and the random-residue runs above.
- `py/phimap.py [PHASES]` (half a minute; 10^6 phases: about 20 minutes per orbit): `phi` of `lean/Map.lean` against
  the machine, and the orbits stay covered.
- `py/tailodds.py [BOUND]` (seconds for 20, six minutes for 30): the exact hazards of the random-residue model.
- `py/phig.py` (a minute): `phiG` in Python with the cell-level local run (as `lean/MapG.lean` computed it until
  9 December 2026), against the plain machine on 3,000 random (M, tail) pairs and on every tail of up to 5 blocks
  of 0..4 run locally.
- `py/localrun.py` (half a minute): the window simulator `lrun`; every tail of up to 6 blocks of 0..5 with 0, 1 or 2
  ones left over, run locally: how the runs leave the window, and the longest.
- `py/deep2.py ORBIT SEED_DIR TARGET [BLOCK]` (14 December 2026; 3·10^8 to 3·10^9 phases: about 1.5 hours):
  continues a `deep.py` checkpoint to TARGET keeping only M mod 3^(TARGET − phase); results in `py/deep_3e9.json`.
- `py/deep.py ORBIT PHASES [BLOCK]` (3·10^8 phases: about 10 minutes, 2 GB; needs gmpy2): the orbits of `phiG` by
  divide and conquer on the low base-3 digits; ORBIT is 103424, 17454, 58362 or 104936.
- `py/orbitstats.py` (9 December 2026): `check` (the block-level phase map equals `py/phig.py` on 23,328 pairs,
  10 minutes), `odds B` (the random-residue model, 10 s for B = 36, a minute for 40), `orbit ORB N` (an orbit's
  statistics against the model, 3·10^8 phases in 20 minutes; results in `py/orbitstats_3e8.json`), `steer` (A0 of
  `lean/Adic.lean`).
- `py/phases.py [PHASES]` (half a minute for 3000): checks `phase` against the real machine on the first nine phases
  from blank tape, lists the halting tails, iterates the phase map from PS(9, []) and prints the largest tails.

## For later

- Nothing computational is left to try for a proof (`dense9`). A halt could only come from running the orbit about
  10^38 phases, which no method in sight can do.

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/lean/check.sh
python3 holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py/phases.py
(cd holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py && python3 phimap.py)
(cd holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py && python3 tails.py)
(cd holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py && python3 phig.py && python3 deep.py 103424 1e7 1e6)
(cd holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/py && python3 orbitstats.py odds 36 && python3 orbitstats.py orbit 9 1e7)
```

## Remainder classes (family survey)

- **Rounds between end events, by remainder class** (trusted). Sample the run whenever the head is in state D reading 1 with only 0s to its left. Read rightwards from the head, the tape is then `A U^m B`: one long periodic block between two short context words. For each class (A, U, B, m mod 3) the next sample is simulated for six values of m and extended as an affine map of m (with a cubic step count). Along the direct run from blank tape to 3·10^9 steps (10 events) the class map predicts the next event in all 7 rounds it applies to. This is an extrapolation checked by computation, not a proof. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- L D 1 check 3e9`
- **184,790 rounds of the class map without a halt** (heuristic). Iterated with exact integers from the event at step 1,429 of the run (A = `(empty)`, U = `1`, m = 75, B = `(empty)`): 184,790 rounds without meeting a halting class; m then has 261,492 bits (about 10^157,432 steps of the machine). 111 distinct contexts occur, the longest of 27 cells. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- L D 1 orbit 184790`
- **No halting class among 5,000 contexts** (heuristic). Breadth first from the starting context, with every remainder at every context (whether or not the numbers can really produce that sequence of remainders, and only for m large compared with the contexts): 5,000 contexts expanded, 5,440 found, to depth 44. None of them halts; the search is not complete (the set of contexts keeps growing), and it says nothing about a halt that needs a context as long as the block itself. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- L D 1 bfs 5000`
- **A halting class is reachable, 108 rounds away** (heuristic). The same search restricted to contexts of at most 26 cells runs to the end: 10,061 contexts (1,649 longer ones are reached but not expanded), and **5 of their classes halt**. The nearest is 108 rounds from the starting context: after the remainders 1^2 2^2 1 2 1^2 2 1^3 2^2 1 2^2 1^2 2^2 1 2 1^2 2^2 1 2^2 1^3 2^2 1 2^2 1 2^2 1^2 2^2 1^3 2^2 1 2 1^3 2^2 1 2^2 1^2 2^2 1 2 1^2 2^2 1 2^2 1^3 2^2 1 2^2 1 2^2 1^2 2^2 1 2 1^2 2^2 1 2^2 1^3 2^2 1 2^2 1 2 (mod 3) the tail is `01011011`, and with m ≡ 1 (mod 3) the machine halts before the next event (all six simulated values of m halt). So, granted the class map, a halt is possible, but only through one prescribed sequence of 108 remainders or a longer one; with remainders like fair dice that is one chance in 3^108 per try. The orbit computed has not come near it. Command: `python3 holdouts/1RB0LD_0RC1RD_1LA1RA_1LE0LE_1RF0LA_0RA---/py/ctxround.py 1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE--- L D 1 bfs 100000 26`

## Pages

- [`pages/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/explainer.html`](../../pages/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/explainer.html)
- [`pages/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/proof-status.html`](../../pages/holdouts/1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA`](../1RB---_0RC0RE_1RD1RF_1LE0LB_1RC0LD_1RC1RA/README.md): rename A→D, B→E, C→C, D→F, E→B, F→A and exchange left and right; it is this table started in state F, in a mirror
- [`1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---`](../1RB1RD_1LC0LE_1RA0LB_1RA1RF_0RA0RC_1RE---/README.md): rename A→B, B→C, C→A, D→D, E→E, F→F and exchange left and right; it is this table started in state C, in a mirror
- [`1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---`](../1RB0LC_1RC1RE_1LA0LD_0RB0RA_1RB1RF_1RD---/README.md): rename A→C, B→A, C→B, D→E, E→D, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
