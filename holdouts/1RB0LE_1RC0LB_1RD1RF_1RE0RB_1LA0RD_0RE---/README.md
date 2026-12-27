# 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---

bbchallenge id 3006, a six-state holdout of group G05 (growth class fixed/sqrt). **Open.** The generic sweep rules
are proved in Lean (kernel). An exact macro simulator, checked against the machine, runs 2.96·10^13 steps without a halt.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 1RC | 0LB |
| C | 1RD | 1RF |
| D | 1RE | 0RB |
| E | 1LA | 0RD |
| F | 0RE | --- |

## What it does

**E-records.** Sample the run whenever the head is in state E on a new rightmost cell (reading 0) with a 1 just
left of it. The tape is then always

    <n0> s1 <n1> s2 ... sk <nk> 1 E>0        <n> = (10)^n,  s = S (= 01100), 0 or 1

The *defect* is the last separator that is not `S`. The *zone* is the blocks after it: `y` first, `z` last, `m` blocks.
One E-record leads to the next, and `c/erec.c` prints every one of them.

**One sweep** (the signals, all in `lean/Gadgets.lean`):
- The head writes a 1 and a leftward signal `A>1` starts.
- Crossing `<n>` costs 2n steps (`across`). Crossing `S` costs 21 steps and leaves `(10)^2 1` (`sgad`). So the zone
  is carried, as `(10)^(y+2) 1 (10)^(w1+2) 1 ... (10)^z 1`, to the defect.
- At the defect the signal turns:
  - defect `1`: 2Y + 4 steps (`turn1`);
  - defect `0` after a block x ≥ 2: 2Y + 16 steps (`turn0`).
- D then runs right. Each `(10)^(w+2) 1` becomes `S (10)^w` (`dunit`). At the blank end D writes the 1 of the next
  record, so the tape is 2 cells longer.

The resulting **generic rules** (`lean/Macro.lean`, for any zone and any tape left of the defect):

    m >= 2:  ... 1 y S w.. S z+2   ->  ... 0 y+3 S w.. S z          4z+4y+40+Σ(4w+26) steps   record_d1
             ... x+2 0 y S w.. S z+2 -> ... x 1 y+5 S w.. S z       12 steps more              record_d0
    m = 1:   ... 1 z  -> ... 0 z+1   (4z+6)        ... x+2 0 z -> ... x 1 z+3   (4z+18)        record1_d1/_d0

About 80% of sweeps follow these rules (9,921 of the 12,434 in the first 2·10^8 steps). The rest are **events**,
all found by symbolic runs and checked against the machine:
- z = 1: the S and the 1 merge into the previous block (+2).
- z = 0: the last S becomes the new defect, ending `0 <2>`, and the old defect freezes.
- `S 1 0 y` → `0 0 1 y+6`.
- `a 0 0 0 y` → `a-1 1 2 S y`.
- `a S 0 0 y` → `a 0 6 S y`.
- `a 0 1 0 y` → `a+y+5`: the defect vanishes.
- At the left edge with no defect, `<2> S` is prepended at every record.
- A frozen 1 met with x = 0 merges blocks and the turn passes on to the next defect to the left.

**Long-run behaviour.** The blocks settle on the values 4^k − 2 (2, 14, 62, 254, ..., 1048574). A block grows
n → 4n + 6 as the defect passes it. So the tape acts as a counter whose digits are runs of equal blocks, and the left
edge grows in bursts of `<2>` blocks. Two snapshots:
- at 2·10^8 steps: about 1,970 × `<2>`, then 137 × `<14>`, then `62 303 853 2150 1118`;
- at 2.96·10^13 steps: 244,161 blocks with one defect, ending `S 1048574 S 1048574 S 491400`.

**Where it could halt.** Only F reads a 1 to halt, which needs `D>1 0 1 1`. The generic turns never do that, and neither do
the eleven turns of `lean/Events.lean`, whatever the first right block is (checked in Lean for Y >= 2; for Y = 0 and 1, with
the zone one block, for the cases listed there). An earlier version of this page said that a halt needs a first right block Y <= 1. That is
not so: a halt also comes from a cluster of old defects on the left. **`cluster_halts`** (`lean/Sweeps.lean`, kernel): an E-record
whose left end is `<1> 0 <0> 1 <0> 1 <0> 1 <1> 0` halts in the next sweep, for every zone. The run from blank tape
has not formed this cluster. To form it, two block sizes must run out at the right moments: a block must reach 0
while the pending `0 <0> 1 <0> 1` is still there, and later again with a block of 2 next to the cluster (worked out from
simulated runs, not proved). Random and exhaustive searches over tens of millions of small lists found no list with every
separator whole that halts; the other tripling list, `1RB1LC_1LA0RE_0LD---_1RE0LF_1RF0RD_1LD0LB`, has such lists and halts at the same cluster.

None of the 891 window rules met in the long run halts.

### Does the real run build the cluster? (25 December 2026)

* **A simulator on the list** (`c/lists.cpp`, integers of any fixed size). It keeps the block lengths as numbers, keeps a run of equal blocks as one entry
  and crosses such a run at once when the state repeats after one block of it. Its tapes equal the machine's at all 18,587 E-records from the 30th
  to 3*10^8 steps; with and without the jumps over runs, the first 127 run-outs of the last block (to 10^19 steps) are the same.
  It ran until the tape was 10^917 cells wide, about **10^1830 steps: no halt and no cluster.** The list stays short, a few thousand runs.
* `0 111 00` at the defect is not a new case: the signal leaves the same cells of it as of `10 10 10`.
* **Why it is unlikely.** In random tests on small lists (`c/coincidences.cpp`: about 10,000 lists, the last block forced to run out at chosen moments) the
  cluster never appeared with fewer than three run-outs close together, and 8 times with exactly three. In the real run, pairs of run-outs within 300
  cells are common (about one run-out in six: a block of 30, then one of 125, 62 cells apart), but a third close one happened
  only once in 11,547 run-outs, when the tape was 424 cells wide. If later places were random, the chance
  of a third would be of the order of one over the width of the tape. This is a heuristic: the run has no random element.

## The whole run as a game on block lengths (27 December 2026)

**Proved** (Lean, kernel, `lean/Game.lean` and `lean/HaltNeeds.lean`). Read the tape from the head to the left at an E-record. `01`
belongs to a block, and `00110` is a separator. The first thing that is neither decides the sweep, for a first right block y:

| nearest cells | result | rule |
|---|---|---|
| `1` | y + 3, then `0` | `trn_1` |
| `0010` | y + 5, the word is gone | `trn_0010` |
| `000` | y, `S`, a new block 2 | `trn_000` |
| `001110` | the signal passes it like three blocks, and the next word decides | `trn_001110` |
| `001111` | no rule; the only place where a halt can come from | |

These four rules hold for every size and every tape further left. They contain all the rare turns of `lean/Events.lean`. Small zones
and a last block of 0 or 1 are covered as well, so every sweep of every tape of finite length is covered except at `001111`.

**What a halt needs** (`halt_needs`): if the run halts, then at some E-record the tape is made of `01`, `00110` and `001110` up to a
`001111`. This sharpens the theorem below: the four 1s are the first thing that the signal cannot pass, and the exception of a single
`01` at the end is gone. It is not enough for a halt, since many such tapes go on.

**A proved simulator** (`next_ok`). It keeps the block lengths as numbers and rows of equal blocks as one entry. A row is crossed at once:
the rules run on one block of the row with everything left of it unknown, and if the defect comes out as it went in, the same
happens at every block of the row. c sweeps that leave z in the last block take at least c(c + 2z) steps.
- No halt in 10^60 steps by the kernel alone (`lean/GameRun.lean`, about a minute).
- No halt in **10^3000** steps with `native_decide` (`lean/GameRunBig.lean`, 2.5 minutes; `lean/check_game.sh`). The run of
  `c/lists.cpp` had reached about 10^1830.

**The two partners** (`lean/Partners.lean`). [`1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---`](../1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---/README.md) and
[`1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---`](../1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/README.md) have this table with other names of the states (the
second in a mirror) and start in other states. Lean proves the translation, so both theorems hold for them: the same condition for a halt, and
no halt in 10^2000 steps each (`lean/PartnersRun.lean`).

**Not proved:** that the run never meets a `001111`.

## Can the last block be left open? (27 December 2026)

**Computed** (`c/open_last_block.cpp`; searches, not proofs). A proof that `001111` never leads to a halt would be easiest if it did not have
to know when the last block runs out. Two searches from the tape of step 431 test this. They use the four rules, and run the machine
itself at a `001111`.

- **The last block may run out at any sweep, but keeps its parity.** An even block leaves 0 and makes a new defect, an odd one
  leaves 1. No halt among the 15,473,652 tapes found with at most 260 cells; 390,034 wider ones were left out. The word `001111` does form,
  at 155 of these tapes, so it cannot be excluded this way, only the halt behind it.
- **The zone is forgotten as well**, so that a new defect may arrive at any sweep. Now a halt appears, at width 70 (none at 40, 50 and 60).
  On that path 1s gather at the left end until the tape ends in `1111 0 <1>`.

So an invariant has to know something about the zone, such as which blocks are even. Whether parity is enough is open: the first search
is bounded, and closures over windows of up to five blocks did not close.

**At a `001111`** (computed with single runs of the machine): followed by `0` and a block of at least 2, the signal came back on
all of the 14,220 random tapes with no second `1111` further left. Followed by `0 <1>` and blank cells, the machine halts.

## What a halt needs: four 1s in a row (27 December 2026)

**Proved** (Lean, kernel only, `halt_four_ones` in `lean/FourOnes.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`).
Look at the tape whenever the head is at the right end: state E on a 1, blank tape to the right. If the run from blank tape
halts, then at its last such visit the tape, read from the head to the left, has four 1s in a row, and either
- those four 1s come right after two 0s (`001111` read to the left, so `111100` on the tape; or `01111` right behind the head), or
- the tape begins with exactly one `10` read to the left (rare).

The argument holds for every tape, not only for those of the known form: from any other tape the machine comes back to the
right end before it can halt. It is the theorem of [`1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---`](../1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/README.md#what-a-halt-needs-four-1s-in-a-row-27-december-2026),
which has the same table in a mirror, started in another state. The certificates here have 7,213 and 6,258 local situations.

**What this says about the cluster.** The left end of the halting family above, `<1> 0 <0> 1 <0> 1 <0> 1 <1> 0`, is `10 0 1111 00`
on the tape, so it is of exactly this kind. The cluster is no longer just one way to halt that was found: every halt goes through
a `111100`, except perhaps from a tape that ends in a single `01`. **Not proved:** that the run never builds one. In its first
8*10^9 steps the run has no four 1s in a row at any of its 89,749 visits of the right end in state E (`c/ends.c`).

## Status and evidence

**Lean, kernel only** (`lean/Gadgets.lean`, written by `py/gen_gadgets.py` with `bbtools.symtm.prove`): `sgad`,
`turn1`, `turn0`, `dunit`.

**Lean, kernel only** (`lean/Macro.lean`):
- the encodings `blk`, `sS`, `sl`, `rd`, `zone` and `erec`;
- `across`; `apass` (the leftward pass over any number of `S w`); `dpass` (the rightward pass);
- `to_turn` and `from_turn`;
- **`record_d1`, `record_d0`, `record1_d1`, `record1_d0`** (the generic sweeps, exact step counts) and `rcost_eq`
  (the closed form);
- `fsteps431` and `reach431`: blank tape reaches `<2>S<2>S<2>S 1 <5> 1 E>0` at step 431. `reach457` is the next
  record by `record1_d1`.

**Lean, kernel only** (`lean/Events.lean`, written by `py/gen_events.py`; `lean/Sweeps.lean`), 25 December 2026:
- eleven rare turns (`turn_*`), each for every first right block of at least 2 and every tape around it, with the short cases
  Y = 0 and 1 (`short0_*`, `short1_*`) that stay within one turn;
- `sweep_two`, `sweep_one`, `sweep_zero`, `sweep_single`: any turn combined with any way the last block can end, for zones of any length;
- `cluster_halts`, `cluster_halts_single`: the halting family above.

`py/check_events.py` compares these and the generic rules with the real run: of the 18,615 sweeps in the first 3*10^8 steps they
cover 18,598, and every predicted tape is the real one. The other 17 have a zone of one block below 2.

**Lean, native_decide**: `blank_runs_native`, no halt in 10^7 steps (`lean/Blank.lean`).

**Computed (trusted)**:
- `py/mac15b.py` is the macro simulator. Each sweep is a symbolic run (`py/symrec.py`) on a window: the defect
  region and the last block exactly, the middle zone abstracted, extra steps 26 per collapsed block plus 4 per
  cell. Rules are cached, and two-record events are fused.
- It matches the whole tape and step count at every E-record of the first 2·10^8 steps
  (12,384 compared from its start record at step 3513; `py/cmpm.py`, against `c/erec.c`), and at the sampled records to 4.09·10^9 steps (`py/verify_e27k.py`).
- `py/mac15c.py` is a run-length version; `py/test15c.py` checks it against 12,014 records, with 0 mismatches.
- `py/long15.py` (mac15b with linear jumps): 5,692,991 sweeps, 2.9654·10^13 steps, no halt. It was stopped at
  that point by the time limit, not by a halt.

**Heuristic**: the halting argument above, and the counter picture. Neither is proved.

**Open**: whether it halts. No closed language of macro configurations is known; closures over cells and over lists of blocks,
with the far blocks abstracted in several ways, either reached the halting cluster or did not finish.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/lean/check.sh
holdouts/1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/lean/check_game.sh      # the long runs, 5 minutes
python3 holdouts/1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/py/gen_gadgets.py     # rewrites lean/Gadgets.lean
python3 holdouts/1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/py/gen_events.py      # rewrites lean/Events.lean
python3 holdouts/1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/py/check_events.py 3e8   # about half a minute
clang++ -std=gnu++17 -O1 -DBITS=1024 -o lists holdouts/1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/c/lists.cpp && gcc -O2 -o records holdouts/1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/c/records.c
./records 300000000 | tail -n +30 > r.txt; ./lists $(head -1 r.txt) 60 18587 | cmp - r.txt   # list simulator against the machine
./lists $(head -1 r.txt) 50       # to about 10^487 steps, seconds; BITS=4096 goes to 10^1830
g++ -O2 -o open_last_block holdouts/1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/c/open_last_block.cpp
./open_last_block parity 01010101011001100101001100101001100101 200 99   # seconds; 260 needs a minute and 3 GB
./open_last_block nozone 0011001010011001010 70                          # finds the halting path
gcc -O2 -o erec holdouts/1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/c/erec.c
./erec 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE--- 200000000 > e2e8.txt          # every E-record
cd holdouts/1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/py
python3 mac15b.py 12400 m.txt && python3 cmpm.py ../../../e2e8.txt m.txt   # macro vs machine: compared 12384 bad 0
python3 test15c.py ../../../e2e8.txt
python3 long15.py 3e13 long15.log                               # hours
```

## Layout

| path | what it is |
|---|---|
| `lean/Machine.lean`, `lean/Blank.lean` | the machine and bounded runs (generated) |
| `lean/Gadgets.lean` | cell gadgets (generated by `py/gen_gadgets.py`) |
| `lean/Macro.lean` | encodings, passes, the generic sweep rules, the reach from blank tape |
| `lean/Events.lean` | the rare turns (generated by `py/gen_events.py`) |
| `lean/Game.lean`, `lean/GameRun.lean`, `lean/GameRunBig.lean` | the four rules, the proved simulator on block lengths, the long runs |
| `lean/HaltNeeds.lean` | what a halt needs |
| `lean/Partners.lean`, `lean/PartnersRun.lean` | the same for the two machines with this table |
| `lean/Sweeps.lean` | whole sweeps with a rare turn or a last block that runs out; the halting cluster |
| `py/check_events.py` | checks the sweep theorems against the real run |
| `c/erec.c`, `c/records.c` | direct simulators printing every E-record |
| `c/lists.cpp` | the list simulator with jumps over runs of equal blocks |
| `c/open_last_block.cpp` | two searches with the length of the last block left open |
| `c/coincidences.cpp` | how many run-outs the halting cluster needs |
| `py/symrec.py` | one sweep, run symbolically on a macro configuration |
| `py/mac15b.py`, `py/mac15c.py` | macro simulators (flat and run-length) |
| `py/cmpm.py`, `py/test15c.py`, `py/verify_e27k.py` | checks against `c/erec.c` output |
| `py/long15.py` | the long run |

## For later

- **A full macro step.** Define `mstep` over the list form and prove it sound, as in the worked example. The
  run-length form `mac15c.py` is the natural state space.
- **A non-halting proof.** Find an invariant on macro configurations that the events keep and that excludes the cluster
  `0 <0> 1 <0> 1 <0> 1 <1> 0`. It has to show that the last block never runs out three times at nearly the same place, a statement about block lengths as numbers.
- **A faster simulator.** Speeding the run up further needs level-2 acceleration: detect cycles in the run-length
  snapshots when the defect passes a run of equal blocks `4^k − 2`.

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 2.50x10^13 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.04x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 2,150 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE--- 400
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---`](../1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---/README.md): rename A→D, B→E, C→A, D→B, E→C, F→F; it is this table started in state C
- [`1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---`](../1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/README.md): rename A→B, B→C, C→D, D→E, E→A, F→F and exchange left and right; it is this table started in state E, in a mirror

<!-- end of related machines -->
