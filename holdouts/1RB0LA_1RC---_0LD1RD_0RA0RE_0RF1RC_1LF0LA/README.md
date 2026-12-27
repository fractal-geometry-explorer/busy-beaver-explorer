# 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA

bbchallenge id 7846. One of the six-state holdouts whose halting from blank tape is open (group G13). Family: **recursive counter riding a growing wall**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LA |
| B | 1RC | --- |
| C | 0LD | 1RD |
| D | 0RA | 0RE |
| E | 0RF | 1RC |
| F | 1LF | 0LA |

## What it does

One of three G13 machines with the same behaviour (with `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` and `1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC`).
After a short start the tape is: debris on the far left, a solid **wall** of 1s, and right of it a short **list**
of blocks. The head shuttles between the wall and the end of the list; each return to the wall makes the wall 3
cells longer, so the tape grows linearly while the list stays short (161 cells after 10^9 steps).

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
(with `c/blkev.c`) checks the map on every wall visit: in the first 10^9 steps 1,311,505 visits follow it
(1,311,477 after one pass, 28 after two or three, the intermediate visit being in another state), and
4 passes reach the wall, where the map does not apply. At the end the wall has 3,954,209 cells and the
list is `4 2 1 1 1 2 1 1 8 1 1 1 3 1 1 1 1 3 1 2 1 1 T5`.

### The wall and collapses

When the first 0 is next to the wall, or `a 1 0` has the wall as `a`, the wall takes part. In
`1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` this caused a collapse at step 1,858,969: the list became `1 T0`, the
tail swallowed the wall, and the head swept left over older walls of lengths 8192, 2048, 512, 128, 32 (ratio 4),
erasing them into markers `1^6 0^(2*4^k - 2)`, before a new wall started. So the run has epochs.

### Halting

The machine halts if and only if the run reaches D>0 0 1 (Lean, `halts_iff_crit`). B is entered only by A0 = 1RB; A is entered by A1 and F1, which move left and leave a 0 right of the head, and by D0 = 0RA. So the only halt is D>0 0 1, 0 A>0 1, 0 1 B>1.
In 10^9 steps D reads a 0 exactly 25 times: 11 times followed by 0 0 0 (first step 42, last 20,653,972), 14 times by 1 1 1 (first 262, last 4,054,180), never by 0 1. All 25 are in the starts and restarts (steps up to 2,740; 3,775,216 to 4,370,514; 13,579,469; 20,653,972). In passes that follow the map D always reads a 1.

## Phase 2 results

`lean/Rules.lean` (`py/gen_rules.py`, symtm) proves the 11-step unit `L 110 111 B>000 R -> L 111 B>000 111 R`
for all tapes; `lean/Unwind.lean` chains it: `L (110)^n 111 B>000 R` reaches `L 111 B>000 (111)^n R` in 11n steps.
(Phase 3 below proves most of the pass map; the wall and collapse events are still not proved.)

## Phase 3 results

`lean/HaltIff.lean` (hand-written, kernel): `halts_iff_crit`: HaltsFromBlank <-> the run reaches a configuration
`D>0 0 1`. The proof is the invariant `Safe` (while no such configuration has occurred, A on a 0 has a 0 on its right and B reads a 0),
kept by every step from a non-critical configuration (`safe_step`).
`c/crit.c` counts how often state D reads a 0 and what is right of it (numbers above).

### The pass map in Lean

`lean/Sweeps.lean`: `rsweep`, `lsweep`: both sweeps for every list of blocks and any tapes around them. State D turns
`1 0 1 1 (111)^j` (a block as D meets it) into `0 111 (011)^j`; state A with the cursor `A>0 000` turns that into
`0 1^(3j+3)`, four cells further right.
`lean/PassTail.lean`, `lean/PassRules.lean`: with a visit written `visit L ks j` = `L 0 D>1 0 ks Tj` (any left tape L),
four complete passes for every list: `pass_tail` (`ks Tj -> ks j T0`, j >= 1), `pass_zero` (`ks T0 -> ks 0 T0`),
`pass_split` (`ks n 0 T0 -> ks (n-2) 1 1 T0`, n >= 3), `pass_merge` (`ks a 1 0 X -> ks [1^(3a+3) X]`, a >= 1, any tape X:
this is both `a 1 0 T0 -> T(a+1)` and `a 1 0 1 Y -> (a+2) Y`). Each adds `111` on the left (the wall grows by 3).
`lean/PassRel.lean`: the inductive relation `Reach` (rules sweep, bounce, tail, zero, split, split2, merge) and `reach_sound`,
`pass_sound`: every derivation is a run of the machine from a visit to the next visit. The bounce (`bounce_turn`, 19 steps)
is `n 0 1 Y -> (n-2) 1 2` with the right sweep going on into Y (n >= 3), so the recursive rule of the pass map needs no
induction on the nesting. Fixed turns used: `tail_turn` 32 steps, `turn_T0` 54, `turn_split` 66, `turn_empty` 8,
`wall_turn` 15 (all by `rfl`).
`split2` (`turn_split2`, 91 steps) is the end `ks 2 0 T0 -> ks 0 1 1 T0`.
`py/passrel.py 1000000000`: of 1,311,509 pairs of consecutive wall visits, 1,270,317 are one proved pass (zero 460,247,
merge 321,518, tail 243,654, split 122,579, split2 122,319), 27 are two or three proved passes in a row, none contradicts
the relation; not covered: 41,162 pairs of the shape `2 0 1 Y`, 3 with `1 0` at the wall.

A proved fact and a conjecture: `wall_turn` (`0 A>0 000 0 X -> 111 0 D>1 0 X`) holds for any left tape, so it needs only two
0s, not a wall. Conjecture (not checked): in the case `2 0 1 Y` the block 2 becomes an empty block while the sweep goes on
into Y, the returning sweep turns at that empty block and a new pass starts on the right part alone; that would be how a
wall starts, and why `py/passmap.py` sees some visits only after two or three passes of the map.

Restarts of this machine (observed, `c/crit.c ... show`, `c/blkev.c`, `tmrun ... at A L`): at the wall visit of step 3,734,901
the list is `0 1 2 2 2 2 2 1 1 1 0 T0` next to a wall of 40,124 cells; the head erases the whole wall (a run of 40,113
zeros at step 3,775,536), goes to the left end of the tape and starts again as from blank tape, the old list left as
debris far right. At step 4,047,887 the tape holds walls of 1283, 2048, 512, 128, 32, 8 ones separated by `0 1^2 0`; at
step 4,052,252 they are markers `1^6 0^1279 1^6 0^2046 1^6 0^510 1^6 0^126 1^6 0^30 1^6 0^6`. Last visit of the left end:
step 4,053,763 (122 visits in 3*10^9 steps). In the zeros the list goes through shrinking rounds (it merges into the tail
as T13, T11, T9, T7); at step 13,579,469 walls of 32768, 8192, 2048, 512, 128, 32, 8 ones stand right of the list; after
step 20,653,972 D reads only 1s up to 10^9 steps (at 10^9 steps the wall has 3,952,883 cells and the list reaches the right
end of the tape).

What was tried and did not work: a direct finite-automaton (FAR) closure with hand-made automata that track the last 2 or 3
runs with lengths mod 3 on either side (56 to 475 states) accepts the start configuration, so no proof that way.

## Status

Open. Lean (`lean/Blank.lean`): the halting configurations, no halt in 10^4 steps (kernel) and 10^7 steps
(`native_decide`), and none in 10^143 steps (`lean/CountLong.lean`, `native_decide`, see below). Lean (`lean/HaltIff.lean`, kernel): the machine halts iff the run reaches D>0 0 1. Lean (`lean/Sweeps.lean`, `PassTail.lean`, `PassRules.lean`, `PassRel.lean`, kernel): both sweeps and the pass relation `Reach` with `pass_sound`, for every list. C: no halt in 10^9 steps. The pass map as fitted (`py/passmap.py`): trusted computation for 10^9 steps; the cases `2 0 1 Y` and the passes at the wall are not proved.

### No halt in 10^143 steps, in Lean (27 December 2026)

`lean/Count.lean` proves busycoq's counting lemma (`count_maxQ`, see below) again in Lean's core library, for the three tops
this machine has (`count_max`, kernel): the digits, the turns, the way back with its carries (`RP`), the value (each
increment adds 1 and uses two blank cells) and the uniqueness of the maximum. `lean/CountRun.lean` is a simulator on runs
of equal cells, with lengths of any size: a sweep is one move, and a counter with enough blank cells on its right goes to
its maximum in one move. The code that reads the counter off the tape is proved (`parse_sound`), the code that chooses how
many digits take part is not, but its answer is checked. `go_sound`: the number it returns is a number of steps made without
a halt; only the increments of the jumps are counted, so it is far too small, but always correct.
`lean/CountLong.lean` (`check_long.sh`, 2 minutes): 1.287 billion moves reach the epoch of 238 digits, 3.6*10^143 steps by that count.
The next main epoch has 708 digits (round model below) and is out of reach of this simulator: the time per epoch grows
about 17-fold. Going further in Lean means proving the round model there, as `busycoq/round` does in Coq.

## Later

1. Done in Lean for the cases without the wall (see Phase 3). Still to prove: the case `2 0 1 Y` (the block 2 becomes an
   empty block and the sweep goes on into Y; the return has to cross or turn at that empty block) and the turns with the wall as
   left neighbour. Recipe: simulate the turn from `L blkL(js) D>1 0 R` to the next `A>0 000` (or D cursor), state it with
   `app` words and prove it by `rfl`, then chain with `rsweep`/`lsweep` as in `lean/PassRel.lean`.
2. Classify the passes that reach the wall and find the restart rule. Seen so far: the first entry of the list becomes an empty
   block, the whole wall is erased, the head restarts at the left end of the tape and the new structure later absorbs the old
   list (walls and markers of sizes 2*4^k appear on the way). By `halts_iff_crit` a halt needs D>0 0 1; in the machine
   1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA state D reads a 0 only in these restarts, so the proof has to show that a restart
   only ever shows D the words 0 0 0 0 and 0 1 1 1. Derive the restart from the machine: only three have been seen in 10^9 steps (around steps 1,020, 3,734,901 and 4,050,000).
3. Look for a closed form of the counter (the frequencies halve with depth), which would give the exact growth law.
4. The whole-tape frame-map method of 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC does not apply as it is: the list grows (28 blocks of 0s on the tape at 10^8 steps, 39 at 10^9), and the sweeps cross the whole list. A frame map here would be the pass map on lists, proved by induction on the list.

5. With all turns proved, look for the invariant: a grammar of nested lists (list, wall, older lists in rewritten form, zero
   fields and debris on the right) closed under all rules, in which D never meets `0 0 1` (`halts_iff_crit`). The same Lean files
   should port to the two sibling machines after re-deriving the fixed turns for their tables.

## Neighbour of busycoq's translated-counter proof (5 December 2026)

busycoq (BB6 branch 69c20cb, `verify/PR_TranslatedCounter.v`, from busycoq PR #37) proves that `1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA` never halts.
That table differs from this holdout only in D0 (`1RA` there, `0RA` here). The sibling `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` differs from it in D0 and E1.
busycoq calls the behaviour a "translated base-4 counter with lazy carries": each level counts to an overflow, the
machine replays its own history, and the old counter's remains merge into a counter of level 2m+1 (levels 17, 35, 71, 143,
then 288·4^j−1 and 576·4^j−1). Its `Section Gen` proves the whole argument for **any** machine that satisfies 36
hypotheses: bounded tape rules, a merge chain (`mg0`, `mchain`, `mrec`); the final theorem also needs a start-up run (`LevD 17 47 ...`).

- **35 of the 36 hold for this holdout and for the sibling, with busycoq's own parameters** (erasing state A,
  EXT1 = `0111`, MZ = 6, the same merge words Y0 to Y3 and YR). Checked in Coq 8.20.1: `busycoq/TCNeighbour.v`
  applies `nonhalt_of_base` and discharges them with busycoq's own tactics; `busycoq/check.sh` builds it (about 10 minutes).
  `busycoq/rules.py` repeats the check by plain simulation.
- **What fails is `exhaust`**, the end of an epoch, where state D reads a 0 next to blank tape (the only place D0
  is used). busycoq's machine leaves `0^10 1^12 0111` there. This holdout leaves `0^10 1^12 001111` (two cells wider),
  and the sibling leaves `0^10 1^9 0 1^7`. The words after the merge then differ too, so every later epoch starts from a
  different counter (the epochs end at other places: see `c/crit.c`).
- **What a proof needs:** a new level invariant that carries the trail left of the wall, and new
  epoch lemmas for the machine's own level map. busycoq's rules inside an epoch and its counting lemmas carry over
  unchanged; its `Step` and `Glue` sections (about 2,500 lines, tuned to its own machine) do not.

### Epoch map from jump simulation (5 December 2026, later)

`busycoq/jumpsim.py` simulates with run-length tapes and jumps whole counting phases with busycoq's lemma
`count_maxQ` (inside `Section Gen`; it does not use `exhaust`, so it holds here). `busycoq/jumpcheck.py` replays each
jump by plain simulation (the first jumps all match). Main-counter epochs (base digit D2, counter at its maximum):

| machine | digits at each main epoch | left of the wall |
|---|---|---|
| busycoq's `1RB0LA_1RC---_0LD1RD_1RA0RE_0RF1RC_1LF0LA` | 7, 16, 34, 70, 142 (n → 2n+2) | always blank |
| this holdout | 7, 22, 52 (n → 2n+8) | a growing trail |

The trail left of the wall, outer to inner: at 7 digits `1^3 0 1^2 0 1^5 0`; at 22 digits that plus `1^1322 0 1^2 0`;
at 52 digits that plus `1^8630 0 1^2 0 1^137382806 0 1^2 0`. The added blocks have the shape `1^(k+2) 0 1 1 0` of
busycoq's stage-2 trail (`S2T`), which busycoq's machine sweeps away later; here part of it stays.
So the proof is not a re-parametrisation: busycoq's level invariant (`LevD`, `Pc`) needs blank tape left of the wall.

### Past 52 digits: D1 tops, epochs 115 and 238, and a growing restart hierarchy (5 December 2026, Coq thread)

`jumpsim.py` jumps only counters whose top digit is D2 or the lone top, which is where busycoq states `count_maxQ`.
After the 52-digit epoch the run builds counters whose top block is `1^3 0 1^3` (top digit D1), so the simulator
stepped them one increment at a time and seemed to stall in a slow bouncer.

- **Coq:** `busycoq/HoldCount.v` proves busycoq's counting lemma for this machine with the top D1 allowed too
  (`H7846.count_max`, `count_max_D1`; closed under the global context). `busycoq/mkTCD1.sh` copies busycoq's
  `PR_TranslatedCounter.v` up to `count_maxQ` and widens `dtop` from {D2, lone} to {D2, lone, D1}; every proof goes
  through unchanged except one `destruct` pattern. The bounded tape rules come from busycoq's own `rule` tactic.
  Check: `sh busycoq/check_count.sh /path/to/busycoq` (BB6 69c20cb, Coq 8.20.1, about 25 s after busycoq's core files).
- **Simulator:** `busycoq/epochsim.cpp` is a C++ port of `jumpsim.py` that also jumps D1 tops, now justified by
  `count_max`. It gives the same output as the Python version where they overlap. The first D1 jump (at 7 digits,
  688,616 steps) was also replayed by plain simulation.
- **Main epochs** (counter at its maximum `D2^(n-1) D1`; `busycoq/epochs_1.7e9.txt`, 1.7·10^9 macro steps):
  7 (top D1, then D2), 22, 52, 115 (D1, then D2), 238 (D1, then D2). The walls are 7,328 / 40,097, about 2^44.06,
  2^99.61, 2^230.05 / 2^231.60 and 2^476.76 / 2^477.89. So n → 2n+8 holds for 7 → 22 → 52 and 115 → 238, but
  52 → 115 is 2n+11.
- **Restarts:** after every main epoch the wall and the trail are swept into markers `0^g 1^6`, the head restarts
  right of the fixed prefix `1^3 0 1^2 0 1^5`, and the run replays its own history until it meets the first object
  on the right. The highest counter between two restarts runs
  `1* 7* 22* 6 13 6 52* 6 14 6 30 6 14 6 115* 6 14 6 29 6 14 6 59 6 14 6 30 6 14 6 238* 6 14 6 31 6 14 6 30 6 14 6 94 ...`
  (* = main epoch). The pattern is close to a ruler sequence, but the levels between the main epochs change from one
  round to the next.
- **Why a busycoq-style proof is not in reach yet:** right of each restart the tape is a list of marker trains
  (`busycoq/restart_objects.py` decodes them). The markers pile up and do not get cleared. After the 238 epoch the
  list starts `M1295 M8628 M(2^29+676) M(2^29+10,612) M(2^29+169,588) M(2^29+2,713,204) M(2^29+43,411,060) ...`,
  and each excess over 2^29 is about 16 times the one before. These gaps act as digits of a slower counter one level
  up. busycoq's proof handles one level of replay (`LevD`, `Step`, `Glue`). This machine needs the rules of a
  hierarchy whose depth keeps growing, and those rules are not known. What is proved in Coq here is the counting
  step (`count_max`) for all three tops, plus busycoq's bounded rules (35 of 36 hold, `TCNeighbour.v`).

### The higher level as walkers, and a grammar invariant (6 December 2026)

Tools in `higher/` (`sim2.cpp` = `busycoq/epochsim.cpp` plus starting from any configuration and dumping each jump).

- **One restart configuration.** From macro step 13,213 on, every restart has exactly the same left part
  `1^3 0 1^2 0 1^5 0 1^17 0^2 1^3 0 1^3 0 1^2 0 1^3 0 1^3 0 1`, head in C: busycoq's
  `RecT (P 0 1^17) TLone [D2] D1 r`, a 2-digit lone counter at its maximum. The run is a map on the right side r.
- **r is a list** of marks `0^g 1^6`, staircase ends `0^6 1^12 0^2 1^4` and, at the far right, the remains of the last
  main counter. `higher/groups.py` prints it with S_j for busycoq's staircase `SG j` (gaps 2·4^k − 2).
- **Walkers.** Between restarts a counter walks right: it counts through gaps (`count_maxQ`), absorbs each mark it
  meets (`recT_absorb`), and when a lone counter reaches its maximum it drops its top digit and leaves an S2T block in
  its wall (`s2_det`, `s2_phase`). When it has no digits left the sweep turns those blocks back into marks and the run
  restarts at the prefix. All of this is busycoq's generic Gen machinery; only `seed` (restart on blank tape) differs.
- **The higher counter.** With no remains on the right, the largest counter per round follows a ruler pattern
  (6, 13, 6, 27, 6, 14, 6, 59, ...), like a binary counter whose digits are staircases of heights about 6, 14, 29, 59,
  120. Some carries leave a mark behind; these pile up at fixed scales (gaps about 4^14.5 and 4^30.5, six of each by
  2.25·10^9 macro steps), which is what breaks the ruler pattern. A main epoch happens when a walker reaches the old
  counter's remains and merges with them. Nothing new by 6·10^9 macro steps: the run is then crossing a 4^238.9 gap
  toward the 238-digit remains.
- **So there is no LevD-style level formula** to find: the epoch map depends on the growing debris. Instead, at every
  counter jump to 3·10^8 macro steps (6,900 jumps) the tape fits one grammar:
  `P T* (F T*)? | counter (lone, D1 or D2 top) | (0^g 1^6 | E)* (0^g REM)?`
  (T = S2T trail block, F = one frozen counter, only during a merge). Screens: 600 random mark lists with first gap
  at least 40 and any later gaps (odd ones included) never halt in 3·10^6 macro steps (`higher/fuzz2.py`; a first
  gap of 16 does halt in the startup), and 40 random lists with staircase ends stay inside the grammar for 10^6
  macro steps (`higher/closefuzz.py`).
- **Correction (23 December 2026):** the grammar is not closed under the machine: some mark positions inside it
  make the machine halt, so the plan below cannot work as stated. See "Mark positions matter" further down.
- **Proof plan (superseded):** a closed-set argument over this grammar. The walker steps are busycoq's generic lemmas; new pieces
  are absorbing at both gap parities and through E, the restart at P for any r (replacing `seed`), the startup when
  the first mark is at least 40 away, and the merge of a lone counter of any state with the remains. The merge is the
  one hard piece.

## The merge in Coq (7 December 2026)

`busycoq/merge/` (check: `sh busycoq/merge/check_merge.sh /path/to/busycoq`, about 13 minutes; every theorem is
closed under the global context). It builds on busycoq's Section Gen with the holdout's own `exhaust` (nine zeros,
`EXT1 = 0 0 1^4`) and without TM1's merge-word hypotheses (`mkTCGenH.py`); all 32 remaining Gen hypotheses are
proved for this machine in `HoldRules.v`.

- **First half** (`HoldMerge.v`, `merge_half`, `merge_half_m1`): a walker in any state meets the erased remains of an
  old counter (no D3 digit, `Zl D1` or `1^7` tail), the remains count to their maximum, drop into trail blocks and are
  swept back into marks; the walker is left frozen, its nearest mark at least 12 zeros away.
- **Re-pairing** (`HoldMerge2.v`, `lone_repair`): on the tape, a frozen lone walker is a TDig counter with its tokens
  paired one place over, plus one last token. When that token is a 2 (last digit D0 or D2) busycoq's restart chain runs
  for the TDig top as for a lone one (`restart_tp`), and when it is a 3 a one-zero-longer variant does (`rs3`,
  `restart3_tp`). If the re-paired digits end in Dm, the walker resumes as a TDig counter: `frozen_restart`
  (to `W' ++ [D2]`, low digit D2) and `frozen_restart3` (to `W' ++ [D3]`, low digit D0). `merge_lone` is the whole
  merge for the first case.
- **Pending carry** (`HoldMerge3.v`, `pc_walker`): when the frozen lone walker's low digit is D3 and its last digit
  `e` ends in a 3-token (Dm or D1), the walker resumes after 4 or 5 rounds. A counter is handled here as its token
  list: one round (erase to the top, turn, copy back) is generic in the tokens (`round_tok`), and the steps at the
  bottom between rounds are 18 local rules proved by `es'`. Where it ends depends only on the last two tokens.
- **D3 one place up** (`HoldMerge4.v`, `f248_walker`): low digit D1 and last two digits Dm, D3. The first round is
  busycoq's right pass `RP`, whose D3 trigger rewrites the bottom Dm, D3 as D0, Dm. Two token rounds follow.
  `f248_RecT` and `pc_RecT` restate both endings as busycoq `RecT` states.
- **The real merges** (`frozen_walkers.json`, frozen walkers read from the run): every one is covered. The 22 -> 52
  walker fits `frozen_restart` (`Example f116`). The 7 -> 22 and 115 -> 238 walkers fit `pc_walker` (`f56_fits`,
  `f488_fits`), and the 52 -> 115 walker fits `f248_walker` (`f248_fits`). Still open: the first half for remains
  with a D3 digit or a `Zl D3` tail (the 22 -> 52 epoch), and the general case of walkers whose re-paired digits end
  in D0, D1 or D2, which no real merge needs.

## Mark positions matter (23 December 2026)

Lead 11 of the 23 December list asked to carry the lone-top proof of
`1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA` over to this machine. There is no finished proof to carry: that machine
is still open at one exact non-coincidence (see its README, "Open (the remaining gap)"). What does carry over is its
negative finding, that gap sizes matter, and it refutes the grammar plan above.

- **Counterexamples inside the grammar.** From the restart tape `L0 C> r` (the left part every restart has since
  macro step 13,213), the right side `r = 0^g 1^6` followed by blank tape makes the machine halt for `g = 3994`
  (after 271,808 steps) and `g = 4001` (594,435 steps). Among `g = 1..6000` the only other halts within 300,000
  macro steps of the jump simulator are the known start-up cases 16 and 23. Plain simulation: `higher/anygaps_cex.py` (2 s). The earlier random screens
  (`fuzz2.py`, `closefuzz.py`) missed these because the windows are two values wide.
- **What goes wrong.** The walker that starts at `L0` on blank tape builds a 6-digit counter, counts it down and
  dies 3,978 cells to the right, where its last counter `1 2` is at its maximum. 3994 = 3978 + 16 and
  4001 = 3978 + 23: the machine halts when a walker dies with a mark exactly 16 or 23 cells ahead, the same two
  distances as at `L0` itself. One cell more or less and the mark is absorbed harmlessly.
- **More marks, more windows.** With two marks, `r = 0^a 1^6 0^b 1^6`, the halting pairs lie on lines `4a + b =`
  const (absorbing a mark multiplies what the counter still needs by 4): (3970, 90), (3972, 82), ..., (3990, 10),
  each with a twin 7 cells on, and a few isolated pairs. `higher/gapscan_two_marks.txt` lists the 223 halting pairs
  with `a` in 3890..4010 and `b` up to 90 (`higher/gapscan.py`, jump simulator).
- **A real restart, one gap changed.** The right side of the restart at macro step 13,213 with its first gap
  changed from 1257 to 3487 halts after 373,027 steps (plain simulation, same script). Changing that gap to any
  other value in 1..4000 except 16, 23 and 3994 does not halt within 400,000 macro steps.
- **Where the real run stands.** A dying walker leaves the staircase end `0^6 1^12 0^2 1^4` where it died; the halt
  is a mark 2 cells behind it. In the restart dumps of the real run the gap behind every staircase end is at least
  36,098 cells: 17 distinct gaps in 3·10^8 macro steps (`higher/deathgaps.py`), 35 in the 6·10^9 macro steps of
  the project notes, the others between 4^13.3 and 4^238.9. Several are (22/15)·4^k plus a much smaller term for k = 29, 61,
  123 and 219 (five of them at k = 61, the smaller term growing 16-fold from one to the next), so the gaps follow
  a law, which is not yet written down.
- **Consequence.** No invariant that forgets the gap lengths can prove this machine: non-halting needs the exact
  position of every walker's death relative to the marks, for all levels of the hierarchy, which is the same kind
  of statement the lone-top machine is stuck on. The pieces already in Coq (the counting lemma, the 35 local
  rules, the four real merges) stay valid; what is missing is exact level arithmetic including the debris, not a
  closed set.

## The exact round model (23 December 2026)

`higher/round/` is a model of one whole cycle, from one restart `L0 C> r` to the next, that works on numbers
instead of tape cells. It is checked against the jump simulator, not proved.

- **State.** While a lone walker counts, the tape left of it is fixed by four values: the list of trail blocks
  `ks`, the trail length `T`, the counter value `v` and the digit count `n` (the digits are the unique expansion
  of `v` with digits -1, 0, 1, 2; checked on 2,796 jump states). `model.py` has the same five steps as the
  lone-top sibling's `py/round_check.py` (plain increment, even mark, odd mark, overflow, overflow at a staircase
  end), with this machine's constants: an even mark adds 6 to `T` and multiplies the value by 4; the staircase end
  `0^6 1^12 0^2 1^4` gives `T + 25`, `v -> 64v + 191`, `n + 3`; a walker that dies at its maximum leaves
  `0^(kl-24) 1^6`, its trail as marks, and a new staircase end.
- **Merges.** When the walker reaches the remains of the old main counter the model hands over to the jump
  simulator for two short stretches (arrival to the merged counter, and the overflow back to `L0`); the merged
  counter's long run through the staircase is done by the same value rules (`hyb.py`). Merged digit count =
  walker digits + remaining digits + 2.
- **Agreement.** All 88 cycles between the first 90 restarts of the simulator (6·10^9 macro steps) are reproduced
  exactly, including the four merges. `higher/round/check.py` repeats this for the first 30 restarts in a minute.
- **Beyond the simulator.** `far2.py` iterates the model from restart 89. Restarts 90..937: no step's side
  condition fails, so no halt. Two more main epochs: cycle 90 merges a walker at level 467 with the 238-digit
  remains into a counter of 708 digits, cycle 266 gives 2,102 digits. The epochs so far are 7, 22, 52, 115,
  238, 708, 2,102; the rule n -> 2n + 8 stops at 238. `far_log_90_937.tsv` has one line per cycle.
- **Structure between merges.** The level at which the walker of a cycle dies follows the ruler sequence
  5, 13, 5, 29, 5, 13, 5, 61, ... (2^(j+3) - 3), with the gap behind the new staircase end near 4^13.4, 4^30,
  4^61.5, 4^123.5 for levels 5, 13, 29, 61, and the distance to the main counter's remains for the higher ones.
- **Margins.** The halting cases are a step whose side condition fails by a fixed small amount. Over cycles
  1..937 the smallest margins are: odd mark 2 (always at level 5), overflow 4 (level 5; 410 at level 13, 682 at
  level 29), overflow at a staircase end 27 (level 13) and 43 (level 29), death gap and staircase gap at least
  4^13.39. They repeat identically from cycle to cycle at the low levels and grow with the level, the same
  picture as for `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA`.
- **What is still missing.** A proof needs these margins for every level and every cycle, including the merges,
  which the model computes but does not explain. That is the open statement of the lone-top sibling plus the
  merge arithmetic; neither is done.

### Margins at every level of the pure run (23 December 2026, later)

`higher/round/margins.py` runs the model on the pure run (walkers from blank tape right of `L0`, no main-counter
remains) and tabulates every side condition by level; 10,000 cycles were run, levels up to 8,126 digits.

- **The safety statement.** A walker with `n` digits that reaches its maximum with `J` half-cells of gap left
  is safe if `J >= 2n + 5`. An odd mark needs `K >= 2n + 5`. (These are the model's conditions; the machine halts only at the
  one distance of `Halt.v`, see below.)
- **Ruler levels.** At `n = 2^(j+3) - 3` (5, 13, 29, 61, 125, 253) three things repeat in every cycle that reaches
  the level: the odd-mark margin is exactly 2 (`K = 2n + 7`); the short overflow has `J = n + 14` (27, 43, 75,
  139, 267; the model's `overe` step, `n >= 13`); and the ordinary overflows have small values in closed form,
  `J_0 = 19(n+3) + 137`, `J_(i+1) = 16 J_i + 3(n+3) - 39` (checked for n = 29, 61, 125; n = 5 has 19 and 289,
  n = 13 has 441, 7065, ... with step `16 J + 9`). So the smallest margins are 4 at level 5 and grow linearly:
  410, 682, 1226, 2314 at levels 13, 29, 61, 125.
- **All other levels.** Every other arrival has `J` above `4^(n/2)`, mostly within a factor 64 of `4^n`, and
  every other odd mark has a margin above `10^6`: no near miss in 10,000 cycles.
- **Births.** The first visit to a level is different each time: level 253 starts with a one-off chain 1062,
  19998, 322974, ... (margin 551) interleaved with the regular 5001, 80745, ... A proof has to cover these
  first visits for every level; this is where the lone-top sibling `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA`
  is stuck too. The regular part (the closed forms above) looks provable by induction on the level.
- **One more main epoch in the real run.** The long run of `far2.py` went on: cycle 938 merges a walker at level
  5,338 with the 2,102-digit remains into a main counter of 7,443 digits (again walker level + remaining digits
  + 3), and restarts 939..1961 pass with no failed side condition. The next merge is at cycle 1962. Merges so
  far: cycles 2, 6, 14, 30, 90, 266, 938, 1962; epochs 7, 22, 52, 115, 238, 708, 2,102, 7,443.
- This is the pure run. The real run adds the merges with the main counter's remains; its margins over restarts
  1..937 are the same small values (2, 4, 27, 43) at the same levels.

### The merge shortcut: the old counter's overflow chain (23 December 2026, later)

At a merge the simulator spent almost all its time on one thing: after the walker arrives, the old main counter
sits at its maximum `1 2^(n-1)` on blank tape and overflows one digit at a time, each stage walking over the
whole (very long) left side. The stages follow one rule:

    X 1^W(n) 0^2 [1 2^(n-1)] 01 C> 0^inf   ->   X 1^(2*4^n) 0 1^2 0 1^W(n-1) 0^2 [1 2^(n-2)] 01 C> 0^inf
    W(2) = 20,  W(n) = 4 W(n-1) + 9n + 6        (20, 113, 494, 2027, 8168, 32741, ...)

`X` is arbitrary; the wall must be exactly `W(n)` (with another wall the machine does something else).
`hyb.chain` applies the rule down to `n = 2` and hands back to the simulator.

- **Checked, not proved.** Plain simulation for n = 3..11 with three different `X`
  (`higher/round/chain_plain.py`, 15 s). Against the jump simulator without the shortcut: the merges at cycles 2,
  6, 14, 30, 90, 266 and 938 give exactly the same next restart (3,230 stages in all, n up to 2,102).
- **Effect.** The merge at cycle 938 takes 2 minutes instead of 30; without the rule the merge at cycle 1962
  would take days (one stage per 1.3·10^9 macro steps, 7,441 stages).
- **Result with the rule.** The merge at cycle 1962 (walker at level 8,126, old counter 7,443 digits, 7,410
  stages skipped) takes 11 minutes and gives a main counter of 15,572 digits, the predicted walker level +
  remaining digits + 3. Restarts 1963..5475 then pass with no failed side condition; the smallest margins are
  still 2 (odd mark) and 4 (overflow) at level 5. Epochs so far: 7, 22, 52, 115, 238, 708, 2,102, 7,443, 15,572.
- A proof would be an induction on n on top of the counting lemma; the rule has the same shape as the lone
  walker's overflow step with other constants.

### The merge shortcut, second part: the merged counter's return (23 December 2026, later)

After the merged counter (top digit `tp`, `n` digits 2, lowest digit 1) reaches its maximum on blank tape, the
machine makes `n` passes over it and returns to `L0`. With the left side `X = P0` + trail blocks `1^k 0 1^2 0`
and the wall `1^W`, the next restart is, in closed form (`hyb.back`):

    0^(k1-26) 1^6,   0^(k-2) 1^6 for each later block,   0^G REM(n)
    G = W + 3n + 6 (tp = 2),   G = W + 2*4^(n+1) + 3n + 7 (tp = 1)

- **`REM(n)`** is `1^7 (0 1^6)^k` followed by a short tail, the same for both top digits and independent of `W`
  and `X`. On every pass the wall grows by 3 and the digits right of a marker are incremented like a counter;
  the tail is that small counter after the last pass (`n - k` grows like log n: `/9/7`, `/9//7`, `/3/3/3/7`, ...
  for n = 3, 4, 5). It is computed by plain simulation on a small tape (`higher/round/p3rem.c`, about 32 n^2
  steps: 1 s for n = 2,101, 50 s for n = 15,571) instead of the jump simulator on the real tape (10 minutes).
- **Checked, not proved.** `higher/round/back_check.py`: 114 synthetic tapes (both top digits, n = 3..40, several
  walls, one or three blocks) against the jump simulator. Real run: with both shortcuts the model reproduces the
  earlier results exactly from restart 89 to 5475, including the merges at 90, 266, 938 and 1962.
- **The arrival too.** The stretch from the walker's arrival to the old counter's first counting state is short in
  machine steps (about 100 per walker digit) but slow in the jump simulator, whose steps slow down on very long
  tapes. It touches nothing left of the walker's wall and moves the wall by a few cells only, so `hyb.arrive`
  runs it by plain simulation (`higher/round/arrive.c`) with the trail blocks dropped and a short wall, and
  splices the result back. Checked against the jump simulator on every recorded merge.
- **Result.** With the three shortcuts the merge at cycle 1962 takes 99 seconds, and the merge at cycle 5482
  (walker at level 28,089, old counter 15,572 digits) takes 16 minutes and gives a main counter of 43,664 digits,
  again walker level + remaining digits + 3. Merges so far: cycles 2, 6, 14, 30, 90, 266, 938, 1962, 5482;
  epochs 7, 22, 52, 115, 238, 708, 2,102, 7,443, 15,572, 43,664. No side condition of the model has failed.
- **The merge at cycle 18,826.** Here the walker (level 106,584) meets the remains of the 43,664-digit counter,
  whose tail contains a double blank. Walker and remains then form one lone counter that is not at its maximum, so
  there is no overflow chain; it counts on to a merged counter with top digit 2 and 150,250 digits (again walker
  level + remaining digits + 3). The jump simulator first stalled here for 80 minutes: `sim2.cpp` refused counters
  of more than 100,000 digits (a fixed bound in `parse_rect`) and stepped plainly. With the bound raised the stretch
  takes 2.5 seconds; the whole merge takes 86 minutes, 80 of them the plain simulation of the remains (`p3rem.c`,
  quadratic in the number of digits). Epochs so far: ..., 43,664, 150,250.
  `p3rem.c` now saves its state (bit-packed tape, about 1 MB for 500,000 digits) every 5 minutes and at the chunk
  deadline, and resumes from it, so the remains of a later merge can be computed across 2-hour chunks. An
  interrupted run (18 interruptions, 12,000 digits) gives the same output as an uninterrupted one.
- **The remains in closed form.** `REM(n)` no longer needs the plain simulation. `REM(1) = 1^7 0 1^6 0 1^3 0^2 1^7`,
  and each further digit adds one cell `0 1^6` after the leading `1^7` and sends one signal through the double
  blanks from left to right. At `1^a 0^2 1^b` with `a = 3` the piece `0 1^3 0^2 1^3` becomes `1^6` and the signal
  dies; with `a >= 6` the piece `1^6 0^2 1^3` becomes `0 1^3 0 1^6` and the signal goes on; a signal that reaches
  the end puts one blank before the final `1^7`. So the tail of the remains is a counter that is stepped once per
  digit (`hyb.rem_rule`, 3 seconds for a million digits; the tail never exceeds 20 runs up to there).
  `higher/round/rem_check.py`: the rule equals the plain simulation for every n up to 300 and for n = 1,000, 3,001,
  12,000 and 20,011, and it equals the remains of the 150,250-digit merge as computed by `p3rem.c` in the run.
  The rule was found from the data and is not derived from the machine's transitions.
  The model also no longer walks over the whole tape at every cycle (`model.cycle` re-normalised all 358,000 runs
  twice per cycle; restart tapes are already normalised and the far part is untouched): 24 times faster at that
  size, identical tapes on 150 cycles from cycle 22,373, and `check.py` and `margins.py` unchanged.
  Three more changes for the cycle in which a walker climbs through the whole remains (cycle 61,834, about
  490,000 marks with numbers of up to a million bits): `Z2` in closed form instead of a sum, the bound test `cap`
  answered from bit lengths where they decide it, and one error message no longer formatted at every mark. Half of
  that climb then takes 160 seconds; before, the cycle had not finished in an hour.
- **The merge at cycle 61,834.** The model reaches cycle 61,833 with no failed side condition. At cycle 61,834 a
  walker at level 343,792 arrives at the remains of the 150,250-digit counter. The arrival and the overflow chain
  (150,248 stages) are computed by their rules; in the stretch after the chain the walker turns every chain block
  `1^(2*4^j)` into a mark of the next staircase, and this is still done by the jump simulator. Three changes make
  it feasible: (1) the simulator reads and writes numbers beyond 64 bits in compact form (`P<e>+<k>` for
  `2^e + k`, `P<e>-<k>`, otherwise hexadecimal), so a chain block is a dozen characters instead of up to 90,000
  decimal digits; `hyb.chain` keeps the blocks symbolic (`h.Pow`) and the gaps of the result line are converted
  one at a time (`h.LazyRuns`). (2) The simulator's jump rule computed the counter value digit by digit with
  big-number multiplications at every jump, quadratic in the digit count; the digits are now packed straight into
  the limbs. The stretch at cycle 5,482 went from 426 s to 3 s with the same result. (3) The trail blocks left of
  the walker's wall, which the stretch does not touch, go to the simulator as small stand-ins. With these the
  merge takes about 20 minutes and 5 GB (5 minutes climb, 8 minutes simulator, 6 minutes for the merged counter's
  run through 150,250 marks): the merged counter has 494,045 digits (343,792 + 150,250 + 3). Checked: the merges
  at cycles 938, 1,962 and 5,482 give the same tapes as the previous code, and `check.py` matches on its 30
  restarts.
- **The sweep after the chain as a rule.** Traced step by step at the cycle-90 merge, the stretch after the chain
  has two parts. First the head sweeps left over the chain blocks, 16 steps a block: in state F on the last 1 of
  `... 1^B(k+1) 0 1^2 0 1^B(k) | 1^6 0^(B(k-1)-2) 1^6 ...` it goes to `... 1^B(k+1) | 1^6 0^(B(k)-2) 1^6 0^(B(k-1)-2) ...`
  (`B(k) = 2*4^k`), starting from the bottom `... 0^30 1^6 0^6 1^12 0^2 1^4`. Then it passes once through the
  walker, which takes zeros from the first gap only. `hyb.cycle` now starts the simulator in the middle of the
  sweep (new start-state option `SIM_ST`) with the top two blocks left, the first gap exact and stand-ins for all
  marks behind it, and puts the true marks back afterwards; no block of the chain is held as a number any more.
  The simulator now reports the deepest run it read on each side (`TOUCH` on stderr), so the stand-ins are not
  merely unchanged but provably unread, both these marks and the trail blocks left of the wall. Checked: equal
  tapes with and without the rule at the merges of cycles 90, 266, 938, 1,962, 5,482 and 61,834, and
  `check.py` and `back_check.py` match. The merged counter's run through the marks (`tdig_run`) no longer computes
  a power per mark (six times faster at cycle 5,482), and the simulator's jump rule finds its jump length from
  one pass over the digits instead of one pass per candidate length (walker pass at cycle 5,482: 2.5 s to 0.2 s,
  same output). What is still simulated in a merge: the arrival remainder and the walker pass after the sweep.
- **Run state.** `far2.py` writes and reads its checkpoint as a stream (pickling the multi-GB state in memory
  doubled the footprint; one run was killed for memory at cycle 76,211 while a comparison ran beside it, and
  resumed from its checkpoint).
- **Compact numbers and in-place cycles.** After the merge the run stopped twice for memory. Cause: every 2^k
  cycles the walker climbs its whole staircase (peak level 130,942 at cycle 78,218, 261,886 at cycle 94,602), and
  the model wrote each of the n gaps `2*4^j - 2` it leaves as a plain integer, n^2/4 bytes (17 GB at 94,602); the
  stored tape held the same staircase (3 GB at cycle 88,650). `higher/round/sp.py` stores `s*2^e + d` with a small
  `d` and behaves like an integer (small additions, halving, doubling, parity and size comparisons work on the
  compact form, anything else goes through the plain integer and is packed again; 2 million operations checked
  against plain integers). `model.KS` builds the staircase gaps in this form, tapes and checkpoints hold them.
  `model.cycle_rev` does a cycle in place on the tape stored far end first, so a cycle costs what it changes, not
  the tape's length (300 cycles on the 990,000-run tape: 0.4 s instead of 31 s, same tapes and margins).
  Check: `far2.py` started from the seed replays the whole history in minutes, and its log agrees with the
  original run's on every one of the 88,561 cycles 90 to 88,650 (run count, peak, death gap, all margins, merge
  levels), with the same tape at cycle 61,833 as the plain-integer code.
- **Climbs in batches; merges at cycles 127,370 and 357,514.** With the compact numbers the run went on: at cycle
  127,370 a walker at level 523,774 absorbed the 494,045-digit counter (chain of 494,043 stages, by the sweep
  rule), giving 1,017,822 digits; at cycle 357,514 a walker at level 1,840,582 absorbed that one, giving
  2,858,407 digits. The second took 63 minutes, with cost growing as the square of the level, because a climb
  updated the walker's value (millions of bits) at every mark. `model.batch` does a run of plain steps at once.
  On a stretch `0^g 1^6` with `g` even and large a step is `u = v + g/2`, required `-4^(n+1) < u <= M(n)`, then
  `v = 4u`, `T += g + 6`, `n += 1`. Since `u' = 4u + g'/2`, the upper bound at the last step implies it at all
  earlier ones (`M(n+1) = 4M(n) + 5`) and the lower bound at the first step implies it at all later ones
  (`u/4^n` never decreases), so only the first and last `u` are computed, the last as one sum of shifted terms.
  The same batch serves the merged counter's run through its marks. Check: replay from the seed with batches,
  log equal to the step-by-step run on all 162,433 cycles 90 to 162,522 (both merges included); the climb to
  level 261,886 takes 5 s instead of 48 s, the merge at 127,370 three minutes instead of nine.
- **Merge at cycle 1,045,130.** A walker at level 5,499,940 absorbed the 2,858,407-digit counter (2,858,405
  blocks by the chain rule, 2,858,403 by the sweep rule), giving 8,358,350 digits, in 420 s. The first attempt ran
  out of memory at 13.8 GB: the merge driver built the full digit tape of the merged counter although only the
  fallback path reads it, and kept every intermediate tape (16 million runs each) alive to the end. Both are fixed
  (peak now about 8 GB). The run log keeps only notable cycles and a summary of the rest, and the simulator's
  position field sums small run lengths apart (it was quadratic on tapes with millions of runs). This merge was
  computed once and is not cross-checked.
- **Shared runs in merges.** The tapes of a merge are lists of runs `[symbol, length]`, tens of millions of them,
  nearly all with small lengths. `h.run` gives one read-only object for each small run (changing it raises), used
  by the merge code's parser, `runs_of` and `norm`. On the merge at cycle 127,370 the result is the same tape and
  the merge's memory above the resting tape falls from about 2,100 MB to 430 MB. The resting tape of the run
  (`model.cycle_rev`, `far2.py`) uses the same shared runs; they are saved as plain lists. Replay of cycles
  119,179 to 127,370 including the merge gives the same tape, with 248 MB at rest instead of 358 MB.
- **Cycle 2,093,706.** The next walker reached the remains and ended as a counter of 16,744,910 digits (level
  16,744,909), with no chain stage and no digit run after the arrival, as at cycle 18,826 (level 150,249). This is
  an absorption all the same, done inside the arrival stretch (plain simulation): see the count at cycle 5,935,242
  below. By that count the walker's own level was 16,744,909 - 8,358,349 - 2 = 8,386,558 (not logged at the time;
  an inference). 363 s, memory peak 8.3 GB. Computed once, not cross-checked.
- **Memory for tapes of hundreds of millions of runs.** Staircase gaps `2^e - 2` are shared through a table by `e`
  and a cycle's new near end is built as shared runs; the run spaces its saves by the time a save takes (a save of
  90 million runs takes over a minute). The event at cycle 5,935,242 (below) first failed three ways, each fixed:
  `h.fmt` and the merge parser built one string object per run (10 GB for 200 million runs; now block by block and
  token by token), the simulator kept 48 bytes a run plus a token list while loading (now 16 bytes, loaded straight
  from the text, array reserved), and the old tape stayed in memory during the merge (now the state is saved first
  and `hyb.cycle(own=True)` empties it). The sweep rule builds only the top chain blocks. Simulator checkpoints are
  skipped for tapes above 20 MB of text, so such a stretch is redone after a stop. Each change gives the same tape
  on the replay of cycles 119,179 to 127,370 with its merge, and passes check.py and back_check.py.
- **Cycle 5,935,242.** The walker arrived at level 30,729,896 and ended as a counter of 47,474,808 digits (level
  47,474,807 = 30,729,896 + 16,744,909 + 2): it absorbed the whole 16,744,910-digit counter of cycle 2,093,706.
  The absorption happens inside the arrival stretch, so the record shows no chain stage and no digit run, as at
  cycles 18,826 and 2,093,706. 513 s in the run. The remains of the new counter are built as shared runs (as plain
  lists they took 6 GB and the run's first pass died there). Computed twice by the same code (a trial and the run,
  same run count 94,963,882); not cross-checked by other means.
- **Every event so far is an absorption of the previous counter.** Counter levels after the events at cycles 90,
  266, 938, 1,962, 5,482, 18,826, 61,834, 127,370, 357,514, 1,045,130, 2,093,706, 5,935,242: 707, 2,101, 7,442,
  15,571, 43,663, 150,249, 494,044, 1,017,821, 2,858,406, 8,358,349, 16,744,909, 47,474,807. Where both are
  logged, the new level is the walker's level plus the previous level plus 2 or 3 (the two counts of the walker's
  level differ by one). For 18,826 and 2,093,706 the walker's level was not logged.
- **Long climbs in pieces.** The run ran out of memory again after cycle 11,851,914: `model.batch` collected the
  terms of all gaps of a climb at once, gigabytes for tens of millions of steps. It now takes at most 2^20 steps at a
  time, and the new staircase is written gap by gap instead of from a list. Same states and tapes as before on 6,000
  cycles from each of two saved states, with three piece sizes.

- **Towards a proof.** The first shortcut is proved in Coq: it is the general lemma `s2_run` of the merge
  development (`busycoq/merge`), and `busycoq/merge/HoldChain.v` states it for this machine as `HChain.chain`
  (closed under the global context, Coq 8.20.1). The lemma holds for any wall `1^(x+2)`; with the wall
  `W(n) = 2*4^n - 3n - 6` of a real merge every block it leaves is `1^(2*4^j)`, as in the rule above. `HoldChain.v`
  needs only `TCGenH.v` up to `s2_run` and `HoldRules.v`; it was compiled against that prefix of `TCGenH.v`
  (20 seconds), because the full `TCGenH.v` did not finish within 90 minutes on the 4-core machine used here
  (it stalls in the late lemma before `Section Glue`). The walker's arrival is covered by `merge_half` only for
  remains without a `D3` digit. The return stretch has no Coq counterpart yet; its natural statement is one pass
  (wall + 3, marker one digit left, one increment of the tail counter) iterated n times.

- **Where the run stops: cycle 11,864,202.** All cycles up to 11,864,201 pass with no failed side condition. In cycle
  11,864,202 the walker climbs to level 47,430,321 and dies there, again with no failed condition, but writing the
  47 million gaps of its staircase needs more than 16 GB together with the 190 million runs of the tape. The run is
  stopped here, with its last saved state at cycle 11,851,915. To go on, the tape would have to hold a whole staircase as
  one object, and a merge would have to work on such objects.

### The near end of the tape is a binary counter, in closed form (24 December 2026)

Between two absorptions the tape near `L0` follows an exact law. Level `j = 0, 1, 2, ...` has `N = 2^(j+4) - 3`
digits and `e = 2N + 3`; its group of marks has the gaps `2^e + D(m)` with

    D(m) = (6e - 38 + 9 (e+17) (-4)^m) / 10,      so D(m+2) = 16 D(m) - 9e + 57.

- **State.** A level has one number, its count `c`. For odd `c` its marks are `m = 1, 3, ..., c`, followed by the
  staircase of a walker with `N` digits; for even `c` they are `m = 2, 4, ..., c` with no staircase. In front of the
  group stands one lead gap, which depends only on the parities of `c` and
  of the count one level below once that level is full.
- **Motion.** A walker that finds an odd level turns it even and goes on; at the first even level it dies and turns it
  odd. Each visit raises `c` by one until the group is full (`c = C_j`); after that visits switch between `C_j - 1` and
  `C_j`. This is a binary counter, the reason for the ruler pattern of levels seen before. (Every second restart is a
  short one below level 0.)
- **Checked cycle by cycle.** `levels_check.py`: no departure over cycles 166,688 to 172,688 of the real run (levels
  0 to 6; lead gaps over the first 2,600 of them) and 4,000 cycles of the pure run (levels 0 to 4). `levels_grow.py`
  builds the lower levels from the formula and grows each next one visit by visit in front of an endless gap: levels
  0 to 6 follow the law up to their full sizes 11, 27, 57, 121, 249, 505, 1015. A walker that passes a full level `j`
  has `2^(j+5) - 3` digits, the size for level `j + 1`; one that passes a level that is not full has one digit less.
- **Why it cannot halt there.** Let `w` be what the walker's counter lacks to its maximum. A mark with gap `g` takes
  `w` to `4w + 5 - 2g` without an overflow and to `4^(n+1) + 5 - 4J` with one, `J = g/2 - w`. With the marks above,
  `w` before mark `m` is `(2A-5)/3 - B(-4)^m/6` in an odd group and `4^(N+1) - (5-2A)/3 - B 4^m/6` in an even one
  (`A + B(-4)^m = D(m)`), and every mark causes exactly one overflow. So `C_j` is the largest odd `m` with
  `0.6 (e+17) 4^m < 4^(N+1)`. As `e + 17 = 2^(j+5) + 14`, the two sides differ at the last mark by a factor near 0.6
  times a power of 2, at every level: the last `J` stays a fixed fraction of `4^(N+1)`, and the smallest `J` in a group
  grows linearly with `N`. No near miss is possible inside a full level. `levels_formula.py` checks the recurrences and
  side conditions exactly for levels 0 to 9 and the factor for levels 0 to 40.
- **Proved for the model (`higher/round/NearEnd.v`, Coq 8.20.1, no axioms).** For every number of full levels, and any
  gap and tape behind them, one restart adds 1 to the binary number whose bits are the parities (the short part in
  front of level 0 is the lowest bit). So with `m` levels, `2^(m+1) - 1` restarts lead from all even to all odd
  without touching anything behind, and the next walker leaves all even and goes on with `2^(m+4) - 3` digits. A full
  size exists at every level: the two sides are `6 (2^k + 7) 4^m` and `5 * 4^(N+1)`, a comparison of two powers of 2.
  `near_end_check.py` writes the tapes out from the Coq definitions; the round model gives the next one in all 486
  cases with up to 5 levels, and every tape of the pure run from cycle 28 to 3,000 begins with one of them.
- **Proved for the machine (`busycoq/round/HoldRound.v`, on busycoq's translated-counter theory, no axioms).** Every
  step and every whole cycle of the Coq round model is a run of the machine, for all counter sizes, gaps and tapes
  behind (`step_sound`, `cycle_sound`). So the near-end law is a statement about the machine (`machine_adds_one`,
  `machine_near_end_law`): from a restart tape with any number of full levels it reaches the restart tape with the next
  binary number, and never halts in between. New for this machine are the staircase end (`TailH.v`: three passes over
  the whole counter, value `v` to `64(v+3)+4`, three more digits) and the restart; the rest is the general part of the
  proof for `1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA`, unchanged, on this machine's tape rules.
- **Levels that are still filling up (`higher/round/Fill.v`; for the machine: `machine_level_fills`).** Behind any
  number `k` of full levels, the next level changes once every `2^(k+1)` restarts. Even with `m` marks: the walker dies
  behind it, and it turns odd with `m + 1` marks. Odd with `m` marks: the walker passes, and it turns even with the same
  marks. This goes on from no marks at all up to the full level, which is then one more bit of the near-end law. The
  proof assumes one thing: that the walker which passes the odd level dies somewhere behind it. The gap it leaves there
  is always long enough for the next visit. `fill_check.py` finds no difference to the round model in 880 visits, and
  the pure run has level 0 in one of these forms on all of the cycles 8 to 1,000 and level 1 on all from 40 on.
- **The levels come out of any tape (`higher/round/Emerge.v`; for the machine: `machine_level_emerges`).** Put any gaps,
  marks and staircases behind `k` full levels. As long as no walker meets a failed condition further out, the next level
  fills up by itself: after `s + 2m` walkers that pass the full levels (one every `2^(k+1)` restarts, `s` = 1 or 2) it
  has `m` exact odd marks, up to all marks of a full level. The reason: a walker's first block is exact when the gap is
  long enough, and every gap it leaves behind that block is long enough for the next one. First gaps close
  to the level's own lead gap are left out here (see the next point). `emerge_check.py` on 1,200 random tapes behind 0 to 3 full
  levels: 1,177 follow the law, on the other 23 a walker fails.
- **The number of full levels grows without end (`Clean.v`, `Grow.v`; for the machine: `machine_levels_grow`).** Put any
  tape behind any full levels (none is allowed too). For every `K` there is a number `q` of restarts, whatever stands
  there, within which `K` more full levels appear, unless a walker meets a failed condition before that. One more level with `h + 1` marks costs at most `2h + 9` walkers past the full levels: at most 3
  until it begins, 2 for each mark, and 4 until it has its own staircase. `grow_check.py`: random tapes behind 0 to 4 full levels
  follow this, or a walker fails. That happens often when the first gap is close to the level's lead gap: the odd step then
  has too little room.
- **The absorptions do not stop the growth.** `Emerge.v`, `Clean.v` and `Grow.v` include them: a walker that reaches the
  remains of the old main counter behind the listed gaps is absorbed, and the restart leaves its blocks, one gap `g` and
  new remains. The proof asks only for `g >= T + 8w + 2*4^(n+2)` (trail `T`, lack `w`, `n` digits on arrival; class
  `Absorb`). `absorb_check.py`: this holds, with much room, at the absorptions of cycles 2, 6, 14, 90, 266, 938, 1,962 and
  5,482 (at 5,482 the gap is about 4^43,664, the bound 4^28,092), and the blocks are kept each time.
- **The absorptions go through on the machine's tape, given room (`busycoq/round/Return.v` to `Absorbed.v`).** The remains of
  a counter have a proved form (`Join.remains`): `1^7`, then tokens `t` written `0^(t-2) 1^3`, then `0^s 1^7`. Read with
  digits `t - 2`, the tokens are a number in base -2 whose value is known exactly; a digit 2 is a carry on its way left.
  - Blanks left on arrival: 0 (`joins`). Walker and remains become one counter. On blank tape every such counter counts up to
    its maximum (`fill`), returns to the restart and leaves remains of the same form (`back`). No condition on the walker.
  - Blanks left: 1 (`freed`). The old counter goes on by itself, reaches its maximum after an exactly known number of
    passes and overflows down to the walker. That leaves a staircase `2*4^j - 2` for `j = m + 1, ..., 2` and a staircase end, and the
    walker is free again. It climbs the staircase to blank tape, fills up there and returns. This is proved when the walker has
    room: `220 + 64*4^m <= 40*4^n + 30v` for `n` digits, value `v` and remains of `m` digits.
  - Together (`absorbed`): the blocks stay, the new gap is long enough for `Absorb`, and the new remains have the same form.
    For this last bound on the gap `Absorbed.room` asks a little more in both cases.
  - `real_levels_grow`: on the machine's own tape, with remains behind any listed gaps, `K` more full levels appear within `N`
    restarts, absorptions included, as long as every walker either dies as in the round model or arrives with room.
  - Who has room (`room_easy`, `no_room`, `room_distance`): every walker with more digits than the remains and `v >= -4^n/2`; no
    walker with fewer digits. By the paper count, a walker lacks room exactly when its last overflow (or its start) was within about
    `4.3*4^m` cells of the remains.
  - Without room it did not halt in any case tried (`noroom_check.py`, plain simulation): 756 walkers with 2 to 7 digits against remains of 1 to 6 digits
    all return to the restart. The counter reaches its maximum on the staircase, and the unused rest of the staircase stays behind the new
    remains. A second walker against such tapes: 4,400 tries of 12 million steps, no halt (many not yet back at the
    restart). The proof does not cover remains with tape behind them.
  - `room_check.py`: at the merges of cycles 2, 6, 14, 30, 90, 266, 938 and 1,962 the remains have exactly this form and the walker
    has room. All eight arrive with 1 blank left.
- **There is one distance that halts (`busycoq/round/Halt.v`, `higher/round/halt_law_check.py`).** A walker with `n` digits that lacks `w` to its maximum
  dies safely when the gap has at least `2w + Z2(n) + 9` blanks left. With exactly 5 blanks less, `2w + Z2(n) + 4`, the machine halts,
  whatever stands behind the mark (Coq: `mark_halts`, and `cycle_halts` from a restart tape).
  - No other distance halted in plain simulation. 24,393 random walks against 2 to 5 marks, half of them aimed close to this distance: the 1,447 that
    meet it halt before the next restart, 22,468 others return, 478 are undecided after 30 million steps. The other failed
    conditions of the model (a short odd mark, a small overflow) are gaps in the rules, not halts. One exception to the rule, a halt less: the two least
    values (`J` = 2, 3 right after an overflow) at an odd mark. Not covered: walks down to 0 digits, and odd marks with under 4 blanks behind.
    Behind unusual tapes left by a failed condition a later walker can still halt (gap 2 behind a staircase end).
  - How close the run comes (`outer.py 7`, 695,688 restarts of the pure run): the least distance in units of `4^n` is
    0.00049 at level 4,095, then 0.0062 (1,023) and 0.0095 (2,047). It gets smaller as more levels are visited, as random fractions would, so no fixed
    share of `4^n` is a safe margin that a proof could use. A halt needs the fraction to be exactly 0, a chance of about `4^-n` per visit.
    In the real run, cycles 90 to 940, the least is 0.145 (level 254).
- **No remainder rule for the distances.** The halting cases are exact distances between a walker's end and a mark, so a rule
  modulo a small number could exclude them. There is none for the moduli tried: over levels 0 to 5 of the pure run the
  214,000 distances take every remainder modulo 3, 4, 5, 7, 8, 9, 11, 13, 16 and 17, for even and for odd gaps.
- **The outer region alone (`outer.py`).** It follows only the walkers that pass all full levels and keeps a staircase as
  one object, so the pure run gets to restart 2.8 million (levels 0 to 8 full) in 3 minutes, with no failed condition.
  How a full level breaks up depends on `j mod 4`: levels 4 and 8 both show the form with the two kinds of group swapped.
- **What this is not.** Not proved: that the walkers never meet a failed condition in the outer region (this is where the
  machine could still halt), and that every walker that arrives at the remains with 1 blank left has room. Room can only
  be missing when the walker overflowed shortly before the remains or is no longer than they are; sizes alone do not exclude that.
  A missing room is a gap in the proof, not a halt seen; the smallest lead so far is 6 digits
  (cycles 2, 6 and 30, the last with 120 against 114), and 684 at cycle 1,962. The machine stays open.
- **Behind the level that is filling up (observed, levels 0 to 3, in front of an endless gap; `levels_far.py`).** While
  level `j` fills, the walkers that pass it have `2N + 2` digits instead of `2N + 3`. They build groups of their own
  behind it, at every doubling of `N`, and these follow the ruler pattern too: for level 1 the walkers have 29, 60,
  29, 122, 29, 61, 29, 246, ... digits. The offsets of these outer marks are not small numbers but fractions of powers of 4
  that grow with `c`. When level `j` is full, the groups behind it break up within a few visits, and one long walker
  absorbs everything there and leaves a single staircase far out (278, 1,070, 4,191 and 16,318 digits for levels 0 to 3).
  Level `j + 1` then starts to fill in the same way in front of it.
- **What that leaves open.** The break-up at the end of a level, and the meeting with whatever stands further out: an
  older staircase or, in the real run, the remains of the main counter (the absorptions). The break-up compares
  fractions like `1.4584 * 2^115` with powers of 2, and compared at levels 0 to 4 it does not settle into one pattern.
  One reason: `C_j = 2^(j+4) - 5, -5, -7, -7, -7, -7, -9, -9, -9, -9` for levels 0 to 9 (the
  term `log4(0.6 (e+17))` grows by 2 every four levels), so every four levels the group is full two visits earlier in
  the ruler pattern of the outer walkers, and the break-up starts from another tape. So a proof has infinitely many
  forms of break-up to cover. One more warning: after the break-up of level 3 the endless-gap
  run entered level 4 with the two kinds of group swapped (odd marks without a staircase, even marks with one of 254
  digits). Neither long run has shown this form in the cycles checked, but a proof has to cover it.

## Pages

- [`pages/holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/explainer.html`](../../pages/holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/explainer.html)
- [`pages/holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/proof-status.html`](../../pages/holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/proof-status.html)
- [`pages/holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/levels.html`](../../pages/holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/levels.html): counter levels, wall and trail per round (both translated-counter machines)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/lean/check.sh
holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/lean/check_long.sh   # no halt in 10^143 steps, compiled code, 2 min
python3 holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/py/passmap.py 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA 1000000000   # the pass map, ~1 min
gcc -O2 -o /tmp/crit holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/c/crit.c && /tmp/crit 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA 1000000000 D   # how often D reads a 0 (add `show` for the tapes)
python3 holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/py/passrel.py 1000000000   # how many passes are proved passes, ~1 min
g++ -O2 -o holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/higher/round/sim2 holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/higher/sim2.cpp && (cd holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/higher/round && python3 check.py)   # round model against the jump simulator, 30 restarts, 1 min
(cd holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/higher/round && python3 levels_check.py pure 2000 && python3 levels_grow.py 4 && python3 levels_formula.py)   # the near end as a binary counter, 1 min
(cd holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/higher/round && coqc NearEnd.v && python3 near_end_check.py 4 1000)   # the near-end law in Coq (8.20.1), and its tapes against the round model, 20 s
(cd holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/higher/round && coqc -Q . BusyCoq NearEnd.v && coqc -Q . BusyCoq Fill.v && coqc -Q . BusyCoq Emerge.v && coqc -Q . BusyCoq Clean.v && coqc -Q . BusyCoq Grow.v && python3 fill_check.py && python3 emerge_check.py 4 && python3 grow_check.py && python3 outer.py 6)   # how a level fills up and comes out of any tape, in Coq and against the round model, 2 min
sh holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/busycoq/round/check_round.sh /path/to/busycoq   # every cycle of the round model is a run of the machine; the near-end law and the absorptions for the machine (Coq 8.20.1, 5 min)
(cd holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/higher/round && python3 margins.py 3000)   # margins by level on the pure run and their closed forms, 30 s
gcc -O2 -o holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/higher/round/chain_plain holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/higher/round/chain_plain.c && python3 holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/higher/round/chain_plain.py   # the merge shortcut rule by plain simulation, n = 3..11, 15 s
(cd holdouts/1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA/higher/round && g++ -O2 -o sim2 ../sim2.cpp && gcc -O2 -o p3rem p3rem.c && gcc -O2 -o arrive arrive.c && python3 back_check.py && python3 check.py && python3 absorb_check.py && gcc -O2 -o noroom noroom.c && python3 noroom_check.py second && python3 halt_law_check.py 940 && ./sim2 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA 300000000 rx > first.txt && python3 room_check.py first.txt)   # the merged counter's return, closed form against the jump simulator, 114 cases
```
