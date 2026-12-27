# 1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---

bbchallenge id 122192, a six-state holdout of group G05 (growth class fixed/sqrt). **Open.** The machine is an
exact macro machine on lists of numbers (a fuel counter, done blocks, a window with a dozen local rules). Lean
(kernel) proves one sweep for any list of done blocks and twelve window rules. The full macro machine has been
checked against the real run and runs 187,450 sweeps without meeting a case outside its rules. A run-length version
(`py/blockmap.py`) runs it 10^2708 sweeps (55,882 refills): the fuel never runs out, and six rarer window rules had to
be added on the way (see [Running the fuel counter out](#running-the-fuel-counter-out-24-november-2026)). Lean also
proves that a halt needs four 1s in a row on the tape (see [What a halt needs](#what-a-halt-needs-four-1s-in-a-row-27-december-2026)).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LE |
| B | 1LC | 0RA |
| C | 1LD | 0RC |
| D | 1LE | 1LF |
| E | 1LA | 0LC |
| F | 0LA | --- |

## What it does

**The tape.** Look at the tape each time the head, in state A, is on the leftmost visited cell and reads a 1. Read
from the cell after the head, the tape is blocks of `10` separated by single cells. Write it as a list
`v0 s1 v1 s2 v2 ...`, where each v is a count of 10s and each separator is `.` (0) or `!` (1); blank tape is
`. 0 . 0 ...`. The first number `N = v0` is a **fuel** counter. Then come **done blocks** `w`, each followed by
the separator `sep = 0 1 1 0 0` (`. 0 ! 1 .` in the list). After them is the **window**, the first entry that is
not a done block. The right end of the tape is `... 1 ! 0`.

    cfg N ds W  =  A>1 (10)^N sep (10)^w1 sep ... (10)^wk sep W

**A sweep.**
- The head leaves the left end in state B (`start_s`, `start_z`).
- It crosses each done block in 2w + 21 steps (`rb`), leaving it as `(01)^(w-1) 1010101`.
- It does one local rule at the window and turns back in state A.
- On the way back it puts each block back, two cells further left (`lbA`/`lbD` for w ≥ 4, `lb3A`/`lb3D`,
  `lb2A`/`lb2D`). A 2-block hands the head on in state D, and the next block takes it back to A.
- At the left end the fuel has gone from N to N − 2 (`endA_s`, ...). With fuel 2 it ends at 0. With fuel 0 the
  list `0 sep v1 ...` becomes `2 . v1 ...`: the first done block joins the fuel. With fuel 1 one visit applies two
  rules; this is the one rare case.

**The window rules.** x is the value at the window:

| window | becomes | Lean |
|---|---|---|
| `x s y`, y ≥ 2 | `x+4 s̄ y−1` (separator flips) | `pair_dot`, `pair_bang` |
| `x ! 1 .`, `x ! 1 !` | `x+4 . 0 .`, `x+4 . 0 !` | `p1_bd`, `p1_bb` |
| `x . 1 !` | `x+4 ! 0 !` | `p1_db` |
| `x . 1 . z` | `x+5+z` | `p1_dd` |
| `x ! 0 ! z .` | `x+4+z .` | `merge` |
| `x . 0 . z` | x done, window `1 ! z` | `next` |
| `x . 0 . 0 . 0 ! 1 . v` | x done, window `2 ! 1 . v` | `restart2` |
| `x sep 1 ! 0` (end) | `x sep 2 sep 1 ! 0` | `append` |
| `x ! 0` (end) | `x+1` done, window `1 ! 0` | `end_b` |
| `x . 0 ! 0` (end) | `x+4 ! 0` | `end_db` |
| N's own `x s y` (no done blocks yet) | `x+2 s̄ y−1` | `own_dot`, `own_bang` |

`py/mac14.py` is this macro machine (`step`), with `fast` doing runs of pair rules and appends all at once.

**What emerges.** Each refill turns the leftmost done block into fuel. That fuel pays for runs of pair rules,
which multiply the window by about 4 while they count its neighbour down. Many of the resulting done blocks have
the form 4^k − 2 (2, 14, 62, 254, 1022, 4094, 16382). Long runs of 2-blocks pile up at the right end (10,748 of
them at sweep 74,633). Carries ripple through the middle of the list, a little like an odometer whose digits are
irregular.

## Status and evidence

**Lean, kernel only** (`lean/Rules.lean`, written by `py/gen_rules.py` with `bbtools.symtm.prove`): every cell
piece listed above, for all values of its counts and every surrounding tape. This covers 14 window lemmas and the
pair rule on the fuel block (`own_pair_dot`, `own_pair_bang`).

**Lean, kernel only** (`lean/Macro.lean`):
- the encoding `cfg`, `blk`, `blks` (done blocks nearest-first);
- `rpass` (right pass) and `lpass` (left pass), by induction over any list of done blocks with values ≥ 2. The
  left pass tracks whether the head is in state A or D (`pre`, `preA`, `preD`);
- `sweep_gen`: for fuel n+3, any done list and any window lemma that turns back in state A,
  `cfg (n+3) ds W` reaches `cfg (n+1) ds W'`. `sweep_gen2` (fuel 2 → 0) and `sweep_gen0` (fuel 0 → refill) are the
  same for the other fuel values;
- the window rules `pair_dot`, `pair_bang`, `append`, `p1_bd`, `p1_bb`, `p1_db`, `p1_dd`, `merge`, `end_db`,
  `next`, `end_b`, `restart2` (fuel ≥ 3);
- `own_dot` and `own_bang`, with exact step counts.

`lean/Axioms.lean` prints the axioms: only `propext` and `Quot.sound`.

**Computed (trusted):**
- `py/check.py 2e7` runs the machine 2·10^7 steps and compares every left-end visit (5,072 sweeps) with the list
  the macro machine predicted. It found no mismatch.
- `py/r14.c` prints the tape at every refill up to 10^10 steps. `py/cmp.py` finds the macro machine equal to the C
  run at all 33 refills (74,633 sweeps).
- `py/far.py` ran the macro machine 187,450 sweeps (600 s) without meeting a case outside its rules.

**Not proved:**
- the fuel-1 sweep;
- the two folding windows (`x . 0 ! 0 ! 1 . z`, `x ! 0 . z`), tested against the machine only;
- windows whose value is below the bound in the lemma (x ≥ 1, or x ≥ 4 for `next`, `end_b`, `restart2`,
  `append`);
- the rules other than pair on the fuel block;
- a single map on lists that puts all the rules together;
- and above all, an invariant that keeps the lists inside the rules forever.

Inside the proved rules the machine never reaches its halting move F1.

## Reproduce

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/lean/check.sh
python3 holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/py/gen_rules.py     # rewrites lean/Rules.lean
python3 holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/py/check.py 2e7     # about 10 seconds
gcc -O2 -o r14 holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/py/r14.c && ./r14 1e10 100000 > r14.txt
python3 holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/py/cmp.py r14.txt
python3 holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/py/far.py 1e12 300 600
python3 holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/py/check_rules.py 3000 1 mid   # also fold, fold2, mid0, merge!!
python3 holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/py/check_jump.py 112          # about a minute
python3 holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/py/run_far.py 3000 500        # 50 minutes, to 10^2708 sweeps
python3 tools/foursweep/gen_four_ones.py 1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---   # rewrites lean/FourOnes.lean
g++ -O2 -fopenmp -o all_tapes holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/c/all_tapes.cpp && ./all_tapes 23
python3 holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/py/four_ones.py run 4800    # 40 seconds
python3 holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/py/four_ones.py lists 1 60 1500   # seeds 1, 2, 3: three minutes each
python3 holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/py/list_closure.py 12 4 3 70
```

## Accelerated run (13 November 2026)

Observed, not proved: the accelerated simulator `rsim.py` ran 1.87x10^14 steps from blank tape without reaching a halting transition. Its tape, state and head position were equal to those of a plain C simulator at 6 checkpoints, the last at 1.21x10^10 steps. Of these steps, the part after the last checkpoint rests on the simulator alone, including 1,392 trip-level jumps: a jump applies many identical round trips at once after seeing the same tape shape recur with constant count changes, which is validated against direct simulation but not proved.

```sh
python3 holdouts/1RB0LC_1RC1RA_1LD0RE_1LA1LD_0RA1RF_0LC---/py/rsim_screen.py 1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA--- 400
```

## Running the fuel counter out (24 November 2026)

**The question.** Each sweep spends 2 fuel; at fuel 0 the leftmost done block becomes the new fuel. Does the fuel
ever run out for good, with no done block left, or does the run reach a window that no rule covers?

**The block-list map.** `py/blockmap.py` is the macro machine of `py/mac14.py` on a run-length list: the part left of
the window is a list of `[value, count]` runs of done blocks, the part from the window on is a reversed stack whose items
are raw entries or runs `(v D)^c`. A sweep is O(1) work instead of O(length). `fast()` batches pair runs and appends as
before, and `jump()` crosses a run of equal blocks: it simulates the window across one block, and if the window comes
back to the same pattern in front of the shorter run, with the fuel high enough that no refill can happen, it does the
remaining blocks of the run at once (fuel, sweep count and the done blocks it leaves all scale linearly).

Checks (computed, trusted):
- `py/blockmap.py` equals `py/mac14.py` list for list over the first 30,000 sweeps.
- `py/check_jump.py 143`: with and without jumps the whole list and the sweep count agree at each of the first 143
  refills (2.2·10^10 sweeps). Beyond that only the jump version is fast enough.
- `py/check_rules.py`: every rule, old and new, against one sweep of the real machine (`py/tmsweep.py`) on thousands of
  random lists with a realistic right end; no mismatch.

**New window rules.** The run met six windows the old rules did not cover. Each was read off the real machine with
small values and then tested on random lists:

| window | becomes | first met | Lean |
|---|---|---|---|
| `x . 0 ! z`, z ≥ 2 | x done, window `3 . z−2` | sweep 2.15·10^16 (refill 226) | `mid_db` (x ≥ 4) |
| `x . 0 ! 0 ! 1 . z` | read as one value `x+3+z`, the sweep goes on to the next window | 10^114 (refill 2,110) | tested only |
| `x ! 0 . z` (not at the end) | read as one value `x+1+z`, the sweep goes on | 10^119 (refill 2,252) | tested only |
| `x ! 0 ! z !` | `x+4+z !` | 10^203 (refill 3,829) | `merge_b` |
| `x . 0 ! 0 . w`, w ≥ 1 | `x+4 ! w` | not met | `mid0_d` |
| `x . 0 ! 0 ! w`, w ≥ 2 | `x+6 . w−2` | not met | `mid0_b` |

The last two were added with the folds; the run never used them. `lean/Rules.lean` has the cell lemmas
(`w_mid_db`, `w_mid0_d`, `w_mid0_b`, `w_merge_b`), `lean/Macro.lean` the sweeps (kernel only, axioms `propext` and
`Quot.sound`). The two folds are not in Lean: their right pass leaves the tape in a shape that only the left pass
makes equal to the folded one.

**Result** (`py/run_far.py 3000 500`, log in `data/run_far_20261124.txt`). In 50 minutes the map ran **55,882
refills and 10^2708 sweeps** from blank tape without meeting a window or fuel case outside its rules. At every refill
there was a done block to refill from, so the fuel never ran out. Nothing new appeared after sweep 10^873 (a fold
followed by `next`, refill 17,186). The exponent of the sweep count grows linearly, about 0.048 digits per refill (each
refill does about 1.12 times the work of the one before). At the end the list held 6,030 runs of equal blocks and the
largest block had about 2,700 digits. The picture is the one seen earlier, scaled up: runs of 4^k − 2 blocks, a carry
turning a run of 4^k − 2 into a run of 4^(k+1) − 2 as it passes, and a tail of millions of 2-blocks.

**What this means for halting.** Nothing is settled. Halting needs a window outside every rule whose sweep reaches F1.
The run keeps producing rare new windows (six in the first 10^873 sweeps), so more may come. None found so far leads to
the halting move. What such a window must contain is now known: see the next section.

## A proved simulator, and what a halt needs (27 December 2026)

This machine has the table of [`1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---`](../1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/README.md#the-whole-run-as-a-game-on-block-lengths-27-december-2026)
with other names of the states and in a mirror, and starts in another state. The Lean files there cover it too (`lean/Partners.lean`, `lean/PartnersRun.lean`
in that folder):

- **What a halt needs** (kernel): some visit of the end of the tape at which the cells, read from the head inwards, are made of `01`, `00110` and
  `001110` up to a `001111`. This is sharper than the theorem below. It is not enough for a halt.
- **No halt in the first 10^2000 steps** (`native_decide`, about a minute).

**Not proved:** that the run never meets such a `001111`.

## What a halt needs: four 1s in a row (27 December 2026)

**Proved** (Lean, kernel only, `lean/FourOnes.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`). Take any tape
that is blank on the left, with the head at the left end in state A on a 1. The machine comes back to the left end before it
can halt
- if the tape has no four 1s in a row (`sweep_returns_any`), and also
- if the fuel is not 1 and no four 1s stand behind two 0s, that is, no `001111` on the right and no `01111` right behind
  the head (`sweep_returns_two`).

So if the run from blank tape halts, then at its last visit of the left end the tape has four 1s in a row, and either the
fuel is 1 or four 1s stand behind two 0s (`halt_four_ones`). This holds for every tape, not only for tapes that are lists of
blocks, and it needs none of the window rules. In list form, `001111` is `. 0 ! 0 ! 0 !`.

The proof is two closed sets of local situations for one sweep: 6 cells left of the head, 7 on the right, with a mark on
cells the head has not visited yet; 7,226 and 6,258 situations (`tools/foursweep/gen_four_ones.py` writes them). The general
argument is `tools/lean/TM/OneSweep.lean` and `tools/lean/TM/FourOnes.lean`; the two holdouts with the same table have the
same theorem. With 5 cells on the left or 6 on the right both sets meet the halting move.

**The condition is needed, not sufficient** (computed, trusted):
- `c/all_tapes.cpp 23`: of all 8,388,608 tapes of 23 cells, 18,461 halt in the first sweep. All of them have four 1s in a
  row, and all but 130 have them behind two 0s; those 130 have fuel 1.
- The machine's own run gets four 1s in a row, but rarely, and so far never behind two 0s: in its first 4,800 refills (10^264
  sweeps) the window has them twice, at refills 3,829 (about 10^203 sweeps) and 4,674 (about 10^256). Both times it reads
  `10 ! 0 ! 0 ! 1 . 2`, with a 1 and a 0 before the four 1s, which returns normally (`py/four_ones.py run 4800`).
- 180 random lists of done blocks, up to 1,500 refills each: four in a row at 61 visits, always `x ! 0 ! 0 ! 1 .`, and no
  halt. Two of the lists stopped early at the right end of the tape, at `x . 0 ! 0 ! 0` and `x . 0 ! 1 ! 0`, for which
  `py/blockmap.py` has no rule; the machine itself comes back normally from both (`py/tmsweep.py`).

**What did not work.** "No four 1s in a row" is not an invariant, as the run itself shows. A finite set of local pieces of
the block list (values exact below C, larger ones modulo M, pieces of G + 1 tokens, `py/list_closure.py`) did not close
either: at C, M, G = 12, 4, 3 and 12, 4, 4 it meets a halting window; at 16, 4, 7 it meets a chain of 2-blocks with no end
in view; at 12, 2, 5 and 12, 4, 5 and 8, 4, 6 and 10, 4, 6 it passed 9 million states in 70 seconds without closing. Whether the halting
windows it met can really be reached is not known.

**What is left.** Show that at every visit of the left end the tape has no `. 0 ! 0 ! 0 !`, and no four 1s in a row at all
when the fuel is 1. The run has kept to the first part, as far as its windows show. It is not true from every tape: some
random tapes without four 1s in a row do halt after a while. So a proof must use something about this run.

## Pages

- [`pages/holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/explainer.html`](../../pages/holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/explainer.html)
- [`pages/holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/proof-status.html`](../../pages/holdouts/1RB0LE_1LC0RA_1LD0RC_1LE1LF_1LA0LC_0LA---/proof-status.html)

## For later

Several days of work remain.

0. Show that four 1s in a row never stand behind two 0s in this run (see
   [What a halt needs](#what-a-halt-needs-four-1s-in-a-row-27-december-2026)).
1. Finish the Lean macro machine:
   - the fuel-1 sweep (after `endA_s` with fuel 1 the head runs on into a second pass);
   - window lemmas for small x;
   - the other rules on the fuel block;
   - a function `next : List → Option List` with `next_sound`, as for holdout 1RB0LD_1LC1RD_….
2. Find an invariant on the lists: the shapes that appear at refills are very regular (4^k − 2 blocks, 2-block
   tails). The invariant must be closed under the rules and must exclude every window no rule covers. With it,
   non-halting follows as in the other macro-machine proofs.
3. Speed up `far.py`. After about 150,000 sweeps it slows down sharply because the pair runs get long. A
   closed form for a whole carry would let it go much further.

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machines below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in any of the others, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---`](../1RB0LE_1RC0LB_1RD1RF_1RE0RB_1LA0RD_0RE---/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F and exchange left and right; it is this table started in state B, in a mirror
- [`1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---`](../1RB1RF_1RC0RE_1LD0RB_1RE0LC_1RA0LE_0RC---/README.md): rename A→C, B→D, C→E, D→A, E→B, F→F and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
