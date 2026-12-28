# 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA

bbchallenge id 164904. One of the six-state holdouts whose halting from blank tape is open (group G13). Family: **recursive counter riding a growing wall**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LA |
| B | 1RC | --- |
| C | 0LD | 1RD |
| D | 0RB | 0RE |
| E | 0RF | 0LD |
| F | 1LF | 0LA |

## What it does

One of three G13 machines with the same behaviour (with `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` and `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`).
After a short start the tape is: debris on the far left, a solid **wall** of 1s, and right of it a short **list**
of blocks. The head shuttles between the wall and the end of the list; each return to the wall makes the wall 3
cells longer, so the tape grows linearly while the list stays short (105 cells after 10^9 steps).

At each visit of the head (state D) to the cell right of the wall, the tape right of the wall is a list of
blocks `1^(3k) 0` (k = 0: an extra 0) and a tail `1^(7+3j)`, written `k1 k2 ... kn Tj`. On the way right each block
`1^(3k) 0` is rewritten as `1^3 0 (1^2 0)^(k-1)` and on the way back as `1^(3k) 0` again.

### The pass map (conjectured, checked)

From one wall visit to the next:

- no 0 in the list: `... Tj -> ... j T0` (j >= 1), `... T0 -> ... 0 T0`;
- otherwise, at the first 0, with n the entry before it: `n 0 X -> (n-2) 1 f(X)` for n >= 2, where
  `f(T0) = 1 T0` and `f(1 Y) = 2 step(Y)` (the part after the empty block takes one step of the same map);
- `a 1 0 T0 -> T(a+1)` and `a 1 0 1 Y -> (a+2) Y`.

So the list is a counter whose digits are counters (each deeper rule fires about half as often). `py/passmap.py`
(with `c/blkev.c`) checks the map on every wall visit: in the first 10^9 steps 1,657,122 visits follow it
(1,657,095 after one pass, 27 after two or three, the intermediate visit being in another state), and
59 passes reach the wall, where the map does not apply. At the end the wall has 5,420,553 cells and the
list is `4 4 4 2 4 2 1 1 3 4 0 T0`.

### The wall and collapses

When the first 0 is next to the wall, or `a 1 0` has the wall as `a`, the wall takes part. In
`1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` this caused a collapse at step 1,858,969: the list became `1 T0`, the
tail swallowed the wall, and the head swept left over older walls of lengths 8192, 2048, 512, 128, 32 (ratio 4),
erasing them into markers `1^6 0^(2*4^k - 2)`, before a new wall started. So the run has epochs.

### Halting

The machine halts if and only if the run reaches D>0 1 (Lean, `halts_iff_crit`). B is entered by A0 = 1RB and D0 = 0RB; A is entered only by A1 and F1, which move left and leave a 0 right of the head, so A>0 1 cannot occur. So the only halt is D>0 1, 0 B>1.
In 10^9 steps D reads a 0 33,926,084 times, always with a 0 on its right: next three cells 0 0 0 2,721,021 times, 0 0 1 1,814,007 times, 0 1 0 16 times (last at step 3,941,677), 0 1 1 29,391,040 times. The head was at the left tape end 53 times in 3*10^9 steps, last at step 1,882,323 (tmrun ... at A L).

## Phase 2 results

`lean/Rules.lean` (`py/gen_rules.py`, symtm) proves the 11-step unit `L 110 111 B>000 R -> L 111 B>000 111 R`
for all tapes; `lean/Unwind.lean` chains it: `L (110)^n 111 B>000 R` reaches `L 111 B>000 (111)^n R` in 11n steps.
The pass map and the wall and collapse events are still not proved.

## Phase 3 results

`lean/HaltIff.lean` (hand-written, kernel): `halts_iff_crit`: HaltsFromBlank <-> the run reaches a configuration
`D>0 1`; `halts_iff_crit2`: HaltsFromBlank <-> the run reaches `C>1 0 1`. The proof is the invariant `Safe` (while no such configuration has occurred, A on a 0 has a 0 on its right and B reads a 0),
kept by every step from a non-critical configuration (`safe_step`).
`c/crit.c` counts how often state D reads a 0 and what is right of it (numbers above).

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations, no halt in 10^4 steps (kernel) and 10^7 steps
(`native_decide`), and none in 10^165 steps (`lean/CountLong.lean`, `native_decide`, see below). Lean (`lean/HaltIff.lean`, kernel): the machine halts iff the run reaches D>0 1. C: no halt in 10^9 steps. The pass map: trusted computation for 10^9 steps, not proved.

### No halt in 10^165 steps, in Lean (27 December 2026)

`lean/Count.lean` and `lean/CountRun.lean` are the files of the neighbour `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` with this
machine's table: every tape rule of the counting lemma holds here as well, with the same words and other step counts, so
`count_max` (the counter always counts to its maximum, kernel) and the simulator that uses it as one move (`go_sound`) carry
over unchanged. `lean/CountLong.lean` (`check_long.sh`, 4.5 minutes): 2.65 billion moves, 7.8*10^165 steps when only the
increments of the jumps are counted.

## Later

1. Prove the two sweeps in Lean with `bbtools.seqtm` (a list of blocks `1^(3k) 0` crossed rightwards becomes
   `1^3 0 (1^2 0)^(k-1)` blocks, and back), then the end-of-list rules, then the pass map by induction on the list.
2. Classify the passes that reach the wall and find the restart rule. Seen so far: the first entry of the list becomes an empty
   block, the whole wall is erased, the head restarts at the left end of the tape and the new structure later absorbs the old
   list (walls and markers of sizes 2*4^k appear on the way). By `halts_iff_crit` a halt needs D>0 1; in the machine
   1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA state D reads a 0 only in these restarts, so the proof has to show that a restart
   only ever shows D the words 0 0 0 0 and 0 1 1 1. Derive the restart from the machine; too few have been seen to fit a rule to data.
3. Look for a closed form of the counter (the frequencies halve with depth), which would give the exact growth law.
4. The whole-tape frame-map method of 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC does not apply as it is, for the same reason as for 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA: the list of blocks grows and every pass crosses all of it.

5. Port the pass relation of the sibling 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA (its `lean/Sweeps.lean`, `PassTail.lean`, `PassRules.lean`,
   `PassRel.lean`: both sweeps and most of the pass map proved for every list, the recursion handled as a bounce inside one
   rightward sweep). The structure of the proof carries over; the unit runs and the fixed turns have to be found again for
   this machine's table (simulate each turn, state it with `app` words, prove it by `rfl`).

## Neighbour of busycoq's translated-counter proof (5 December 2026)

busycoq (BB6 branch 69c20cb, `verify/PR_TranslatedCounter.v`, from busycoq PR #37) proves that `1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA` never halts.
That table differs from this holdout only in D0 (`1RA` there, `0RA` here). The sibling `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` differs from it in D0 and E1.
busycoq calls the behaviour a "translated base-4 counter with lazy carries": each level counts to an overflow, the
machine replays its own history, and the old counter's remains merge into a counter of level 2m+1 (levels 17, 35, 71, 143,
then 288·4^j−1 and 576·4^j−1). Its `Section Gen` proves the whole argument for **any** machine that satisfies 36
hypotheses: bounded tape rules, a merge chain (`mg0`, `mchain`, `mrec`); the final theorem also needs a start-up run (`LevD 17 47 ...`).

- **35 of the 36 hold for this holdout and for the sibling, with busycoq's own parameters** (erasing state A,
  EXT1 = `0111`, MZ = 6, the same merge words Y0 to Y3 and YR). Checked in Coq 8.20.1: `../1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/busycoq/TCNeighbour.v`
  applies `nonhalt_of_base` and discharges them with busycoq's own tactics; `../1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/busycoq/check.sh` builds it (about 10 minutes).
  `../1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/busycoq/rules.py` repeats the check by plain simulation.
- **What fails is `exhaust`**, the end of an epoch, where state D reads a 0 next to blank tape (the only place D0
  is used). busycoq's machine leaves `0^10 1^12 0111` there. This holdout leaves `0^10 1^12 001111` (two cells wider),
  and the sibling leaves `0^10 1^9 0 1^7`. The words after the merge then differ too, so every later epoch starts from a
  different counter (the epochs end at other places: in the run of this machine they also differ from both).
- **What a proof needs:** a new level invariant that carries the trail left of the wall, and new
  epoch lemmas for the machine's own level map. busycoq's rules inside an epoch and its counting lemmas carry over
  unchanged; its `Step` and `Glue` sections (about 2,500 lines, tuned to its own machine) do not.

### Epoch map from jump simulation (5 December 2026, later)

The jump simulator in the holdout's folder (`../1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/busycoq/jumpsim.py`) shows that this
machine never reaches busycoq's main counter shape (base digit D2): every counter it builds has the lone top (`TLone`).
Its counters keep growing (74 digits seen), and like the holdout it leaves a trail of `1^(k+2) 0 1 1 0` blocks left of
the wall. Its epoch map has not been worked out.

### Epoch structure: a binary counter of epochs (5 December 2026, thread "Study the Translated Counter sibling")

`py/packets.py` (built on the holdout's `busycoq/jumpsim.py`) follows the run through 4·10^8 jump-simulator macro steps
(32 epochs, counters up to 139 digits, gaps near 2^272 cells). The picture:

- **Restart.** Every epoch starts on a blank left half: the head stands on a 0 and the tape right of it is the seed
  `0^6 1^6 0^6 1^9 0 1^7` (the word busycoq's `exhaust` leaves, in this machine's version) followed by a **stack of
  packets**. All 32 restarts in 4·10^8 macro steps have exactly this seed; the left end of the tape is
  blank each time (unlike the holdout 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA, whose restarts keep a frozen prefix).
- **Packets.** A packet is a staircase of gaps `0^(2^(2k+1)-2) 1^6`, k = m down to 2, then the tail `0^6 1^9 0 1^7`,
  in front of it one to five irregular gaps (`2^14-5902`, `2^14-5971`, `2^15+736`, `2^15-164`, `~2^29`, `~2^31`, ...: the
  remains of earlier walls and of the debris block `1^10536 0 1^2 0`).
- **Climb.** The counter is busycoq's translated counter with the lone top (`TLone`; it never gets the `TDig D2` base of
  busycoq's main epochs). It eats the gap in front of it by `count_maxQ` jumps; at each marker `1^6` it absorbs the marker
  as a new digit (busycoq's `absorb` rule) and goes on into the next gap. Gaps of both parities occur (10413 is odd) and
  both are absorbed.
- **Peak and descent.** When the counter reaches its maximum `1 2^(n-1)` before the next marker (a long gap, or blank tape
  after the last packet, where it first grows by 3 or 4 digits), it **descends**: each step drops one digit, leaves the block
  `1^(2^(2n+1)) 0 1^2 0` left of the new wall and puts the wall at **2^(2n+1) - 3n - 6** for the new digit count n
  (579 of 579 pure descents in 4·10^8 macro steps; 548 of 548 later trail blocks have size 2^(2n+3); the first block of a
  descent is the irregular peak wall).
- **Sweep.** At n = 2 the head sweeps left over the trail and turns each block `1^(2^(2k+1)) 0 1^2 0` into a marker and gap
  `1^6 0^(2^(2k+1)-2)` on the right, down to the left end of the tape (busycoq's `sweep`). So every descent from n digits
  pushes a new packet of height about n onto the stack, and the next epoch starts with the seed again.
- **The epochs count in binary.** The largest counter of epoch j depends only on how often 2 divides j, like the ruler
  sequence. The 31 epochs of the first 4·10^8 macro steps peak at
  `7 15 7 31 7 16 7 67 7 16 7 33 7 16 7 136 7 16 7 34 7 16 7 67 7 16 7 34 7 16 7`: odd epochs reach 7 digits, epochs
  2 mod 4 reach 15 then 16, epochs 4 mod 8 reach 31, 33, 34, 34, epochs 8 mod 16 reach 67, and epoch 16 reaches 136.
  The peak roughly doubles per level, so epoch 2^v builds a counter of about 2^(v+3) digits and needs about 4^(2^(v+3))
  increments: a double-exponential binary counter of epochs, with no sign of an end.

**Halting.** `lean/HaltIff.lean` now also proves `halts_iff_crit2` (kernel): the machine halts if and only if the run
reaches `C>1 0 1`, the head in state C on a 1 with `0 1` to its right. (D is entered by C0 and E1, which move left and
leave a 0 right of the head, and by C1, which moves right; so `D>0 1` must follow `C>1 0 1`.) In the jump simulation state C
reads a 1 148,028,491 times in 2·10^9 macro steps (`py/packets.py nearmiss 2e9`, 32 restarts). The next cell is a 1
148,028,206 times and blank tape 13 times. A 0 follows only 272 times: then the next 1 is 4, 5 or 19 cells away (32 times
each, all inside the restart seed, the same three tapes every time) or at least 10,409 cells away (176 times, the head
at the front of the counter facing a gap). `C>1 0 1` never occurs, nor any `C>1 0^k 1` with k < 4. The counter jumps are
busycoq's `count_maxQ`, whose hypotheses hold for this machine (above), so no halt hides inside them.

**What a non-halting proof needs.** Restart, absorb, descent and sweep as lemmas for every length (the descent and sweep
are close to busycoq's; the absorb at both gap parities and the climb across a packet are new), then an invariant over the
packet stack: every gap is either `2^(2k+1)-2` or one of the irregular head gaps, and the counter value with which the
climb arrives at each marker. The halts-iff rule above says the proof only has to show that each restart replays the
same seed, since every other `C>1` reading meets a 1 or a long gap. The irregular head gaps are the part without a formula
yet: their values (2^15+736, 2^15-164, 2^15-2864, 2^33-272, 2^33+1276, 2^33-4916, ...) come from the peak walls and need
the climb's exact counter arithmetic.

### `exhaust` in Coq, and no small FAR certificate (6 December 2026, thread "Prove the lone-top counter sibling")

- **The end of a lone counter, proved.** `busycoq/Exhaust.v` (built by `busycoq/check.sh`, busycoq BB6 69c20cb,
  Coq 8.20.1) proves this machine's form of `exhaust` with busycoq's tactic: from
  `l 110 0 11 0 1110 111011110 10 C> 0^8 r` it reaches `l 110 A> 0^10 1^9 0 1^7 r`. It needs **8** blank cells, one
  more than busycoq's machine (7); the holdout `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` needs 9 (by simulation). The
  file also proves the other 31 tape rules of `Section Gen` for this table on their own, all closed under the global
  context. So busycoq's `s2end` (which hands `exhaust` exactly `0^7 r`) has to be restated with one more blank cell before
  anything after it can be reused.
- **FAR.** busycoq's FAR closure (`verify/CTL.v`, ported in `tools/far/farclosure.h`) was run with a hand-built
  automaton for the left side: run-length tokens (exact below 64, mod 3 above), a grammar for trail blocks, wall, base
  and digits, and windows of the last 6 to 24 tokens in different regions. The best setting has no false halt up to
  134 million events, with the automaton saturated at about 1.1 million states, but reaches one at 165 million events;
  smaller windows fail within 1.4 to 24 million events. Even a closing certificate of that size would be far larger
  than anything checked in Coq for FAR so far (busycoq's Spaghetti S16: about 43,000 states, 1.9 million events), so
  this route was dropped. The rounds have to be handled by a level invariant, as for the holdout.

### The end of every round in Coq, and gap sizes do matter (7 December 2026, thread "Find which gaps keep the lone-top round safe")

- **The end of a round, proved for every descent.** `busycoq/RoundEnd.v` (built by `busycoq/check_roundend.sh`,
  about 40 s, Coq 8.18.0, no axioms) proves `descent_to_restart`: from the full lone counter `2^N 1` (any N >= 1)
  whose wall `1^(x+2)` sits on a trail of blocks `1^(k+2) 0 11 0` on blank tape (oldest block `1^(kl+2)`,
  kl >= 52), followed by `Z2 N + 8` blank cells, the machine reaches the **restart** `RS(W')`: the fixed left side
  and seed `L0 C> 0 0^12 1^6 0^6 1^9 0 1^7` (the tape every round starts from), with the new stack
  `W' = 0^(kl-52) 1^6 S3B(KS N x ++ ks0) 0^6 1^9 0 1^7` in front of the old remaining tape. It chains busycoq's
  descent `s2_run`, this machine's `exhaust` (8 blank cells), busycoq's `sweep` (each trail block becomes a marker
  `0^k 1^6`), the erasing of the oldest wall, and `ritual`: from state A on blank tape followed by 56 blank cells
  the machine writes the restart tape in 2028 steps (as at the blank start), checked by computation.
  `py/roundend_check.py` compares the theorem's `W'` with the jump simulation: equal in each of the first 8
  rounds (every round ends with N = 1, x = 18 there).
- **The start of a round, too.** `round_start` in the same file: from the restart with 6 blank cells in front of the
  stack, `RS(0^6 r)`, the machine reaches in 1218 steps (checked by computation) the lone counter
  `1^21 TLone [D1;D1;D2;D1;D1;D0] D0` with `r` untouched in front of it. So a round's two ends are both in Coq; what
  is left is the middle, the counter's passage over the stack's markers.
- **Why a cut of busycoq's theory.** In `PR_TranslatedCounter.v` Coq generalises `s2_run`, `count_maxQ`, `incKQ`
  and others over all 36 hypotheses of `Section Gen`, including busycoq's `exhaust` (7 blank cells), which is false
  for this machine. `busycoq/mkTCGenD.py` writes `TCGenD.v`, the same section without `exhaust`, the merge
  hypotheses and the lemmas that use them (`s2end` and the #428 level argument after `dtl`); recompiled, those
  lemmas need only the 31 local rules of `Exhaust.v`.
- **Gap sizes matter: "every gap >= 7" is not enough.** Earlier random tests (packets with all gaps >= 7, up to
  10^40) never failed, which suggested a round invariant that ignores the gap sizes. It is false: from the restart,
  the stack `0^21262 1^6 0^353 1^6 0^6 1^9 0 1^7` makes the machine halt in the first round, 1,872,281 steps after
  the restart (`py/anygaps_cex.py`, plain simulation from state A on `0^56 W`; also (21260, 361), and (21260, 353)
  in the second round). The first gap is long enough for the counter to overflow and descend inside it; the next
  marker then meets a counter of 1 digit with 2 blank cells left, the same failure as gaps 4 and 6 at the start of a
  round. Such gaps form narrow windows that random gaps almost never hit (`py/psim.py`, a jump simulator with a
  lazily chosen stack, finds them by probing where descents happen). With markers allowed only where the counter
  has at least 5 digits (including inside descents), 300 adversarial stacks gave no failure; at 4 digits one did.
  So a round invariant has to bound each gap by the counter it meets, which is counter arithmetic.

### A whole round in Coq, for every packet that passes the counter's checks (7 December 2026, thread "Find which gaps keep the lone-top round safe")

- **`busycoq/parametric/Round.v`** (built by `busycoq/parametric/check_parametric.sh`, about 2 minutes after
  `check_roundend.sh`, Coq 8.18.0, no axioms) describes a round by an abstract state `(ks, T, v, n)`: the trail
  blocks pushed so far, the cells `T` right of the trail's `11` (free ones under the wall plus counter cells), the
  counter value `v` and its length `n`. The digits themselves are left existential, since the value does not fix
  them. `Run` reads the packet segment by segment, each with a side condition on `(T, v, n)` only, where
  `M(n) = (2*4^(n+1)-5)/3` is the full counter `2^n 1`:
  - `0^(2k)`: k increments, if `v + k <= M(n)`;
  - `1^6` (even marker): `v -> 4v`, one more digit, if `v <= M(n)`;
  - `0 1^6 0000 0^(2K)` (odd marker, with K increments of the next gap): `v -> 4(v-2) + K`, if `n >= 1`, the
    marker is not one of three degenerate values (`NDv`), `K >= 2n+5` and there is no overflow;
  - `0^(2c) 0^(2I)` (overflow inside a gap): `v + c = M(n)` and `2n+5 <= I <= 4^n`; pushes the trail block
    `T + 2c - 4n + 1`, and the counter keeps `n - 1` digits with `3v' = 3I - 5 - 4^n`;
  - `0^6 1^6 1^3 0 1^7 0^6` (the old tail): `v = 0 mod 4`, then `v -> 64(v+3) + 16`, three more digits.
- `run_sound` turns a `Run` into machine steps on busycoq's `RecT`, and `round` closes the round: a `Run` from the
  start state `([], 70, 5712, 6)` to `(ks0 ++ [kl], T, v, n)` with `v + c = M(n)`, `n >= 1` and `kl >= 52` gives
  `RS(0^6 seg 0^(2c) 0^(Z2 n) 0^8 r) -->* RS(0^(kl-52) 1^6 S3B(KS n (T+2c-7n-8) ++ ks0) 0^6 1^9 0 1^7 r)`.
  `round_peak` is the same for a round that pushes no trail block (the first round, from the empty packet).
- The steps underneath: the borrow at an odd marker leaves digits outside busycoq's `{m,0,1,2,3}` with its
  automaton; `RPX*.v`, `IncX*.v`, `OddX*.v` and `BorXr.v` extend the digits and the automaton (8 states), `Climb.v`
  shows that `2n+1` increments make the word standard again, `Bridge.v` maps back to busycoq's `RecT`, and
  `GapStep.v`, `Overflow.v` (a partial descent with the trail block written exactly) and `TailC.v` give each
  step with exact cell counts.
- `py/round_check.py` builds the `Run` from a packet and checks every side condition: in the first 8 rounds the
  packet predicted by `Round.v` equals the jump simulation's, and iterating the prediction, 400 rounds pass
  (10,897 increment runs, 14,094 even and 395 odd markers, 3,592 overflows, 395 tails; about 10 s).
- **What is left for non-halting:** to show that the side conditions hold in every round, which is arithmetic on
  the packet family, and that the predicted packet again has that shape.

### The steady level law and the three first-overflow identities (14 December 2026, thread "Finish the lone-top counter proof")

- Write the counter after an overflow at length n as deficit `u = 4^n - J` (J the partial count left over). At a
  level whose rounds are steady, the A round (length n) and the B round (length n-1) run in lockstep:
  `u_1 = 10n + 51`, `u_(i+1) = 16 u_i + 27 - 6n`, and B's counts are `J_i = (u_i - 2n + 9)/4`, so `J_1 = 2n_B + 17`.
  A pushes the block `2*4^n + 6u_i + 10`, B pushes `2*4^n - 6J_i + 10`; each round reads exactly the blocks the
  other pushed. This gives the three identities of the 8 December notes: B's first overflow `I' = 2n + 17`, A's
  first overflow `x1 = 12n + 84`, and B's last gap `2y0_B - 2n_B + 1`. Checked against every overflow of rounds
  1..700 (0 mismatches; scripts and derivations in the project notes `lone-top-identities/NOTES.md`).
- **`busycoq/parametric/LevelLaw.v`** (in `check_parametric.sh`, no axioms) proves the law on `Round.Run`:
  `step` (an even marker then one overflow, block `2*4^(a+2) + 6u + 10` whatever the next deficit), `chain` (a
  list of steps), and `a_gap` / `b_gap` / `firsts` (each round's gaps are the other round's blocks; the first
  values above), and `uA_end` (for n >= 6 no A entry lands in the window `(4^n - 2n - 5, 4^n]`, so a steady list
  always ends cleanly: a congruence mod 144).
- **How a level fills, and what that leaves open.** Levels have A-sizes `n_(j+1) = 2n_j + 2` (7, 16, 34, 70,
  142, 286, 574, ...). While the level below is steady, a new level fills at size `N' = 2n+1` (levels 3, 4, 6;
  level 5 fills at `2n` by a variant with the same algebra). Every filling pass follows one generic step: from
  deficit `e`, reading the other pass type's block `2X + 6w + 10` (`X = 4^N'`) gives `u' = 4e - 3w`; `u' < 0` ends
  the round, `u' > X` ends the pass, otherwise it is an overflow. The first entry comes from the lead, whose
  landings obey `y' = -3y + D(n, m)` with `D` explicit from the steady law below. `py/level_sim.py` is this model
  with formulas only; it reproduces every pass of the exact round model at level 4 (rounds 284..684, through the
  shrinking passes when the level below fills) and level 6 (rounds 3052..9964), and the round model's own checks
  pass in every round up to 10,000.
- **Small overflows: `busycoq/parametric/OverSmall.v`** (in `check_parametric.sh`, no axioms). After an overflow
  the counter has to climb back to standard digits, which takes up to `2a+3` increments; that is why `R_over`
  asks for `I >= 2n+5`. `s2_part` stops this climb after any number of increments; `lead_even` and
  `overflow_even_gap` let the next even marker arrive in the middle of the climb (it is absorbed as a new low
  digit) and the climb finish in the next gap. `Round.v` gets a step `R_overe`: overflow with only `I >= 5`, the
  marker `1^6`, and `K >= 2a+2` zeros of the next gap, value `3v' = 12I - 20 + 3K - 4^(a+3)`. `round_check.py`
  uses it when an overflow leaves `I < 2n+5`. Against plain simulation (`rs.c`, 300 random packets with small
  overflows in the first gap, project notes `lone-top-identities/realcheck/`) every packet with a `Run` gives the
  real next packet (239 of 239, 102 of them through `R_overe`). The others fail only on `I` in 1..4, an odd marker
  right after the small overflow, or a next gap shorter than `2K`, which the counter never produces (its gaps are
  blocks of size about `2*4^n`). Two fixes to `round_check.py` came out of this: after an overflow the round-end
  test now looks only at what is left of the gap, and a blank tail is taken long enough to absorb an odd marker.
  The 400-round run is unchanged.
- **Open (the remaining gap):** with `R_overe` every overflow with `I >= 5` is covered, as long as it is followed
  by an even marker and a long gap (as in the steps of `LevelLaw.v`, where every gap starts with `1^6`). In
  the filling model `J = I` is 5 mod 9 on A passes and 2 mod 9 on B passes, so the one case left is a B-pass step
  value equal to `4^N' - 2` exactly, and `I = 2` really halts the machine (real-machine tests: it corrupts the
  packet, the machine halts in the next round). These values are explicit integers, but they look 3-adically
  random (`v3(J - 2)` is geometric), so ruling this out is a Diophantine statement of the same kind as for the
  Collatz-like holdouts. Heuristically a hit has probability below `10^-80`. Proving non-halting along this route
  needs that statement (plus the rare A-pass first entries that are not 5 mod 9 staying out of `J` in 1..4), the
  births of new levels and the choice between the two filling variants.

### The one distance that halts, and why only odd gaps look dangerous (25 December 2026)

- **Proved (`busycoq/parametric/Halt.v`, no axioms):** a walker with `n` digits that lacks `c` to its maximum ends its round safely with
  `2c + Z2(n) + 8` blanks left or more (`Round.round`). With exactly `2c + Z2(n) + 3` blanks before a marker the machine halts, whatever stands behind
  (`mark_halts`; `round_halts` from a restart). The sibling `1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA` has the same law, also 5 cells short.
  `Z2(n)` is even, so here the halt needs an **odd** gap (in the sibling an even one).
- **Observed (`py/halt_law_check.py`):** in plain simulation of 2,752 small walkers this is the only distance that halts within the round. From a
  restart, first gaps aimed at every near miss followed by random even gaps: no even first gap halts (1,260 tapes, 20 million macro steps
  each), including the overflows with 1 to 4 half-cells left that corrupt the packet. Odd ones halt at `d = 3`, and in a later round at
  `d = -5` and `d = 13` (`d` = blanks minus `2c + Z2(n)`), with 2 half-cells left after the maximum (`J = 2`), and for a first gap of 5.
- **Real run:** in rounds 1 to 4,000 a walker reaches its maximum in an odd gap 2,988 times. `d` is always a multiple of 3, which would exclude
  `d = -5` and `13` (observed, not proved); `d = 3` is not excluded by any remainder tried. In rounds 1 to 1,500 `d` stays at least `0.49 * 4^n` away from 3, in rounds
  1 to 4,000 at least `0.19 * 4^n`. The small margins at small overflows `J = 2n + 17` listed above are all in even gaps.
- **Even gaps are not harmless over several rounds.** From the restart, the stack `0^6782 1^6` (one marker, one even gap) halts in the
  second round, 8,082,669 steps after the restart (plain simulation, `halt_law_check.py`). The first round meets no near miss, but it writes a
  first gap of 21,351 blanks, and that is exactly the halting distance `d = 3` for the walker of the next round. So "all gaps
  even" is no invariant: the machine writes odd gaps itself. By the block formula of `Round.v` (`T + 2c - 4n + 1`) a block is odd exactly
  when `T` is even. `T` starts at 70, becomes odd at an odd marker or an overflow, and changes parity at an old tail. So the first block of a round is
  odd unless an odd marker came before it, or a tail did.
- **Near misses in even gaps can also add up.** They leave damaged tails: `0^6 1^15 0 1^7`, `0^6 1^9 0 1^3 0 1^3 0 1^7`, `0^6 1^9 0 1^13` (`d` = 2 and 4, 6, 8), or a
  clean tail with a gap of 2 or 4 behind it. In 45,000 sampled runs of a second small walker into such a tail, only `0^6 1^9 0 1^13` halts it: at `d = 0` for a marker
  right in front, at `d = -6` with one gap of 30 between (example in `halt_law_check.py`). With two or more stairs in front no run halted.
- **What this leaves:** non-halting still needs the exact value of `d` in every odd gap where a walker reaches its maximum.

### Near misses of a given counter length stop early (27 December 2026)

`py/late_gaps.py` runs the exact round map of `round_check.py` through 9,000 rounds; every side condition of `Round.v` holds in each. For every gap in which a
counter of `n` digits reaches its maximum it records the distance to a halt: `|d - 3|` in an odd gap, `|J - 2|` in an even one, numbers of size up to `4^n`
(`data/late_gaps_9000.txt`). Trusted computation:

- **Each length meets only finitely many distances, and early.** Lengths 6 to 16 meet nothing new after round 46, lengths up to 34 after round 176, up to 105 after
  round 724, up to 284 after round 3,004. Later rounds of these lengths repeat old values exactly. New values after round 3,004 all belong to counters of 285 digits or more.
- **In odd gaps nothing comes near.** The smallest `|d - 3|` there is of the size of `4^n` or larger for every length.
- **In even gaps small distances occur, in regular families.** For `n` = 6, 15, 33, 69, 141, 285 the smallest `J - 2` is `2n + 15` = 27, 45, 81, 153, 297, 585, the first
  overflow of a steady level; from there the distance grows about 16-fold per step (the law `u' = 16u + 27 - 6n` proved in `LevelLaw.v`) until it reaches `4^n`.
  Two filling levels also have distances far below `4^n`: 10^270 at `n` = 570 (`4^n` is 10^343) and 10^1339 at `n` = 2286 (10^1376). These grow from round to round too.
- **So the distances are not spread evenly over `4^n`,** and an estimate that divides the number of values by `4^n` is not justified. The figure 10^-80 above assumed
  that the values left open behave like random numbers; it is a guess, not a bound.

What stays open is how each new level starts and fills: no filling may start at `J = 2`, and no odd gap may give `d = 3`. The steady part of every level is proved. No
invariant of shape can settle the rest, since stacks of the same shape with other gap sizes do halt.

### No halt in the first 1,500 rounds, proved in Coq (27 December 2026)

`busycoq/parametric/Chain.v` (built by `busycoq/parametric/check_chain.sh` after `check_parametric.sh`, Coq 8.18.0, no
axioms) turns `Round.round` into a checker that runs by computation. A packet is a run-length list of bits with counts
in N. A round certificate is the list of `Run` steps (inc, even, odd, overflow, small overflow, tail) and the count `c`
of the last gap. `chk_round` checks every side condition of `Round.Run` in N and Z, matches the steps with the packet
(normal forms of the run-length lists; trailing blanks are absorbed) and computes the next packet; `chk_round_sound`
proves that an accepted certificate gives `RS W -->* RS W'`. `from_blank` starts from blank tape (`ritual` writes the
first restart with an empty packet), and `good_reach` gives the bound.

`busycoq/parametric/emit_chain.py` writes the certificates from the round model of `py/round_check.py`. With 1,500 rounds
(about 80 s; 400 rounds take 8 s) Coq proves `reaches`: **from blank tape the machine reaches, without halting, a
restart whose packet spans more than 10^5653 cells.** The head moves one cell per step, so that is more than 10^5653
steps with no halt. The bound grows only when a new level is born (400 rounds give 10^1516, and rounds 1,500 to 3,200
all give 10^5653).

Most of each certificate is "ladders", runs of the steps `SInc (4^j - 1); SEven` for j = j0, j0 - 1, ..., so a
certificate writes a ladder as `L j0 m` and `Chain.v` expands it. The next jump of the bound comes at round 3,948
(10^21296), but there the packet itself holds about 1.25 billion bits of run lengths, which Coq's binary numbers cannot
hold in memory (over 13 GB just reaching it); getting there needs ladders stored symbolically in the packet as well.

## Pages

- [`pages/holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/explainer.html`](../../pages/holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/explainer.html)
- [`pages/holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/proof-status.html`](../../pages/holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/proof-status.html)
- [`pages/holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/levels.html`](../../pages/holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/levels.html): counter levels, wall and trail per round (both translated-counter machines)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lean/check.sh
holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lean/check_long.sh   # no halt in 10^165 steps, compiled code, 5 min
sh holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/busycoq/check.sh /path/to/busycoq      # Coq: exhaust and 31 rules, ~8 min
python3 holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py/packets.py laws 2e7       # restart seed, descent and trail laws, ~10 s
python3 holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py/packets.py restarts 2e7   # the packet stack at every restart
python3 holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py/packets.py nearmiss 2e9   # every C>1 with a 0 next to it, ~25 min
python3 holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py/passmap.py 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA 1000000000   # the pass map, ~1 min
gcc -O2 -o /tmp/crit holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/c/crit.c && /tmp/crit 1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA 1000000000 D   # how often D reads a 0 (add `show` for the tapes)
sh holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/busycoq/check_roundend.sh /path/to/busycoq   # Coq: end of a round, ~40 s
python3 holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py/anygaps_cex.py        # stacks with all gaps >= 7 that halt, ~1 s
(cd holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py && python3 roundend_check.py 8)   # RoundEnd.v vs the run, ~1 min
sh holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/busycoq/parametric/check_parametric.sh /path/to/busycoq   # Round.v, ~2 min after check_roundend.sh
(cd holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py && python3 round_check.py 8 400)   # Round.v side conditions and packets, ~10 s
python3 holdouts/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/py/halt_law_check.py   # the distances that halt, ~20 s
```
