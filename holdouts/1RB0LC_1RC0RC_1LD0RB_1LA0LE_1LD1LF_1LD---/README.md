# 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---

bbchallenge id 83065. One of the six-state holdouts whose halting from blank tape is open (group G10). Family: **binary-counter-like bouncer with sliding digit markers (chaotic)**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0LC |
| B | 1RC | 0RC |
| C | 1LD | 0RB |
| D | 1LA | 0LE |
| E | 1LD | 1LF |
| F | 1LD | --- |

## What it does

The tape is a list of segments `(10)^x M (10)^y 1` with a marker `M = 0` or `000`. On each sweep the rightmost segments toggle their markers like the low digits of a binary counter; each toggle moves material by one pair (x+1, y-1, or the marker changes form). The right end grows by 2 pairs per sweep, the left end only 69 cells in 10^9 steps (bursts of 3). Segment sizes cluster near 2^k - 1 (511, 1023, 2047, ...). When a segment's fuel y runs out the segments merge or split, and the run becomes irregular.

```
successive sweeps, right part of the tape (a = 10):
step 600,009,840  ... a^771 0^3 a^502 1 a^1031 0^3 a^2542 1 a^1039 0^3 a^30 1^2
step 600,028,604  ... a^771 0^3 a^502 1 a^1032 0   a^2541 1 a^1040 0^3 a^32 1^2
step 600,057,656  ... a^772 0   a^501 1 a^1032 0^3 a^2540 1 a^1041 0^3 a^34 1^2
step 600,076,460  ... a^772 0   a^501 1 a^1033 0   a^2539 1 a^1042 0^3 a^36 1^2
```

## The counter (December 2026)

**Same table as a decided machine, but for one transition.** busycoq's `Sk1Class2_v2.v` proves that
1RB0LE_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- (its TM10, Skelet-1-like class 2) never halts. This machine differs from
it only in A1 (0LC instead of 0LE). The holdout 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- runs this same table
from state D (mirrored, states renamed), so everything below holds for both; `py/counter.py check-pair` checks the
correspondence of the tables.

At each *K-configuration* (B on the blank cell right of the visited tape) the tape reads, left to right,

```
J  digit_{n-1} ... digit_1 digit_0  (10)^a 0 0 0 (10)^b  B>
```

with a left end J and digits `(10)^u 0 (10)^(v-1) 1` (a 1) or `(10)^u 0 0 0 (10)^(v-1) 1` (a 0), the least
significant next to `(10)^a`. These are TM10's digits `d1 u v` and `d0 u v`. The digits are a binary counter, and one
sweep adds one:

- **Carry** (proved in Lean for every digit list, `carry` in `lean/Counter.lean`): the leading digits 1 become 0
  (v loses one), the first digit 0 becomes 1 (u gains one, v loses one), a gains one and b gains two. It takes
  exactly 32 + 8a + 8b + (8u + 4v for each passed digit) + 4v of the stopping digit steps. Hypotheses: every passed
  digit has u >= 2 and v >= 2, and the stopping digit has v >= 2.

That is TM10's rule `M_spec`, with one more hypothesis. **This is where the machines differ.** When the carry passes a
digit 1 with u = 1, TM10 reads A1 = 0LE and goes on to the left. Here A1 = 0LC: C reads the next cell, a 1, and turns
right. The digit acts as a *wall*: the counter below it overflows as if the tape ended there. TM10's own proof never
meets this case, because in TM10 such digits are passed like any other.

The other special sweeps are those of TM10:

- **Drop**: the stopping digit has v = 1; it merges with the digit below it (TM10's `Mdrop_spec`).
- **Overflow**: every digit is 1; the carry reaches the left end J, and a new digit list is written (TM10's
  `O_spec`, with this machine's own J instead of TM10's fixed `1 0 0 1`).
- **Rare**: a passed digit has v = 1. From A this happens 7 times, the last before 10^15 steps; from D it keeps
  happening near the top of the tape.

**Accelerated exact run.** `py/counter.py` runs the counter: it computes when the next special sweep comes (each digit
flips on an arithmetic progression of sweeps), jumps there in closed form, step count included, and runs the special
sweep on a run-length tape with the real transition table. On the first 2·10^9 steps it gives every K-configuration
exactly as a direct simulation does, step counts included (`py/counter.py verify`, `c/ksim.c`), for both start
states. In 15 minutes each:

| start | machine | no halt in the first | digits at the end |
|---|---|---|---|
| A | 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- | 2.6·10^1067 steps (2^1746 sweeps) | 1,769 |
| D | 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- | 2.2·10^691 steps (2^1131 sweeps) | about 1,150 |

(`data/counter_runs.json` has the exact step counts.) These are bounded runs and prove nothing about later steps.

**A counter of counters.** From A, after about 10^15 steps the left end is fixed,
`J = 1 0 0 1 (10)^113 0 1 (10)^355 1`, and so are the six most significant digits, (0, 0, 159), (1, 1, 2621),
(0, 41, 2529), (0, 1106, 3527), (0, 1958, 8620), (0, 847, 8508) as (bit, u, v). The digit (1, 1, 2621) is a wall.
Below these, a few digits count slowly: over the 2,612 overflows after 10^40 steps in a two-minute run, they changed
exactly once every 256 overflows of the counter below them. The halting transition F1 needs F to read a 1; in a
carry sweep F only ever reads 0s (the Lean rule runs to its end), so a halt could only come in a special sweep.

**Why busycoq's proofs of this class do not carry over.** `Sk1Class2_v4.v` (TM12) proves a *halt*: it runs a
composition of one-call segments up to the halting call and checks it by computation. Nothing here points to a halt
within reach. `Sk1Class2_v2.v` (TM10) proves non-halting with a closed invariant on the digit list (`INV`: fuel
conditions v >= R + 1, where R counts the carries still to come, and parities). That is the right kind of proof, but
its invariant assumes that every digit 1 can be passed. Here walls cut the counter into segments, and the overflow of
a segment writes into the segment above it.

## Halting

The only halting transition is F1. `bbtools.ctl` finds closed tape languages (windows of 2 to 6 cells) that cover the run but still allow halts, with only a local constraint near the head: at K = 6 the head cell and the cells to its right read `110101` or `110110`.

## The accelerated run that reached a halt (December 2026), withdrawn as evidence

**Refuted on 9 December 2026.** The run below replaces the low part of the tape by a stand-in, and the real low part
does not behave like it. An untrimmed abstract run (every digit kept; C++/GMP simulator `rsim.cpp` in the project
notes, `notes/skelet1-class2-pair/fuel-lemma/`), lined up event by event with the Lean replay of the top of the tape:
- events 0 to 62,083: the low part is a TM10 counter and satisfies busycoq Sk1Class2_v2's invariant exactly, with a
  factor-2 margin (phase A before each O-M, phase B before each wall);
- from event 62,076 the top of the tape feeds it unequal phases (8192 arrivals, then 2048). Values of one class then
  run down every cycle. Every value keeps its parity along its path except values merged by drops, and about a
  third of that class is even;
- at event 62,084 an even one runs out as `d1(u,1)`, giving a deep `d0(0,·)` 3 digits above the bottom. Deep O-Z and
  wall-Y rebuilds then reset a and b to small numbers, and a fresh small counter runs at the bottom, about 8,200
  digits below the top part, which waits for its next arrival.

So the halt below is a halt of the trimmed model, not evidence about the machine. What the machine does depends on
the fresh counter (it may halt, run forever, or eventually deliver the arrivals), which is the original question one
level down.

**The fresh counter, observed (9 December 2026).** Just after the first deep O-Z of event 62,085 the bottom of the tape
reads: 4 fresh items, one `Y n` with n about 2^8219.1, the 8,203 old low digits (all digits 0), then the top part. In an
exact run (`fresh4.cpp` in the project notes; a copy cut to the 100 lowest old digits reproduces the full run exactly)
every cycle of the fresh counter is one O-Z, one carry, one wall-Y and on average 0.88 drops, and it takes exactly 1
from n and adds exactly 1 to the old digits, as a TM10 binary counter. This held at every one of 70,000 cycles (fresh
depth 8,429, past the depth at which the first counter broke); it is not proved. If it keeps holding, the first
arrival at the top part comes after exactly 2^8203 cycles and event 62,085 (2,048 arrivals) after about 2^8214, well
before `Y` runs out. The lowest old digit then runs out of v around event 62,092 and `Y` around 62,094 (estimate from
the Lean run's arrival counts), so the low part breaks again after a handful of events, far short of the about
2^31.8 arrivals the trimmed run's halt uses.

The original description follows. Not a proof; one step is unproven (and now known to fail). Code: `py/abs/` (abstract digit model `absm.py`, exact RLE check `absrle.py`).

- **Halting mechanism.** When a carry passes a wall, this machine leaves a marker `M = 001` above it and takes one unit
  of fuel from the digit above. If that digit is itself a wall `d1(1,1)` (no fuel left), it becomes `d1(1,0) M`, which is
  a lone `1` inside the tape, and the machine halts when the head next reaches it (F1). In 33,000 random configurations
  run exactly, every halt went this way. Next to the left end the lone `1` is absorbed instead.
- **The run.** `python3 py/abs/halt_evidence.py rules` starts from the exact special sweep 5000 of the run from blank
  tape. After each special sweep it replaces everything from the first digit with both blocks >= 2^30 downward by one
  stand-in digit `d1(H,H)`, H = 2^700, and keeps a, b >= H (this is the unproven step). Runs of plain carries are done in
  closed form (`counter.fast_forward`), the other special sweeps by derived rules. After 4,468,397 accelerated sweeps a
  carry is deferred onto an interior `d1(1,1)`: `… d1(590091,736995) d1(721434,967108) d1(1,0) M …` (4 minutes).
- **Independent check.** `python3 py/abs/halt_evidence.py oracle` does every special sweep by exact simulation of the
  machine instead of the rules (about 5 hours). It halts in accelerated sweep 4,468,398, from `… d1(590091,736995) d1(721434,967108) 1 …`, the same items above the lone `1`.
- **Why the replacement is believed faithful.** It reproduces all 14,545 changes of the top 21 items in 20,000 sweeps of
  the unaccelerated run. The same event, with the same context, appears for thresholds 2^22 to 2^50, stand-ins 2^700 to
  2^2000 and start sweeps 5000 and 7000. With H = 2^700 and H = 2^1500 the whole trajectory is identical: every rule and
  every value below 2^600 agree at every step.
- **What a proof needs.** A lemma that the items above the cut evolve the same for all large enough values below it,
  while the low part overflows only through its top digit. The local rules are checked for this run by the oracle mode;
  general proofs (Lean, as `M_spec` and `O_spec` in Sk1Class2_v2) would make the run checkable without simulation.
  The halting time is astronomically large and has not been estimated.
- **Progress on that lemma (8 Dec).** It now has the shape of busycoq PR 137's hidden-part argument. The top
  items are run exactly; the part below the cut only has to (1) let sweeps pass, at most 65,535 between two top
  events, and (2) lend one value to the item just above the cut at each overflow and take it back at the next.
  Over the whole run no other value from below the cut is ever visible (symbolic run), and sweeps that stop below
  the cut, including every deep drop, change nothing above it (from the rules). Each digit below the cut loses
  exactly twice what the digit above it loses, up to one rounding unit per level per event, so the two digits at
  the cut keep about 2^31 to spare. A symbolic run that keeps the cut digit as an explicit item reaches the same
  halt and computes its drift exactly: it dips by at most 1.2·10^9 against values of 2.7·10^9 and 1.3·10^10, and
  ends exactly 2L + 513 lower (L the loss of the digit above). What remains is to write the case analysis
  (the lower tape is read only through these requests) as a formal statement.

The partner run, 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- (this table from D), showed no halt in about 2·10^8
accelerated sweeps with the same method, after which every item was above the threshold.

## The run in Lean, far past the bounded runs (27 December 2026)

**Proved** (`native_decide`): neither this machine nor `1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---`, the same table from
state D in a mirror, halts in its first **10^2500** steps (`H83065.far_run_big`, `H131775.far_run_big`). A short version
with 10^100 steps is part of `check.sh` (`far_run`, `lean/FarRun.lean`).

- The run is replayed with the proved rules on the exact item lists, every digit kept, nothing replaced by a stand-in
  (`evstepF`, `lean/FastRun.lean`; it is `evstep` of `lean/Run.lean` with a cheaper way to find how many plain carries come
  next). From state A about 45,000 events are needed, from state D about 88,000; the replay from state A stops before event 62,084, where
  the low part of the tape restarts as a fresh counter.
- A plain carry takes at least 8b steps (`carry1_count`) and b grows by two each time, so K plain carries take at least
  8K(K - 1) steps (`ff_count`). The replay stops at the first configuration with K = 10^1250 plain carries ahead (`far`).

The long version takes up to ten minutes for each start (`lean/check_far.sh`). It is a bounded run and says nothing
about later steps.

## What a halt needs: the word `111` (27 December 2026)

**Proved** (Lean, kernel only, `halt_needs_word` in `lean/NeedsWord.lean`; axioms `propext`, `Classical.choice`, `Quot.sound`).
Look at the tape whenever the head is at the right end: state C on a 1, blank tape beyond. If the run from blank tape halts,
then at its last such visit the word `111` stands on the tape, read from the head to the left. From any
tape without the word, whether the run makes it or not, the machine comes back to the right end before it can halt.
The certificate has 750 local situations.

**Computed** (`tools/foursweep/word_run.cpp`). In the first 10^10 steps the word is on the tape at none of the 135,804 visits.
Written into the tape at such a visit, at a random place, the word leads to a halt before the next visit in 265 of 1,000 trials.
So the word is dangerous, and a proof that this machine never halts can aim at one statement: the run never builds it.

## Status

**Open.** The accelerated-run evidence for a halt is withdrawn (previous section). Lean: the generated `lean/Blank.lean` (halting configurations; no halt in 10^4 steps by the kernel, 10^7 by
`native_decide`), and the carry rule for every digit list (`lean/Counter.lean`, from the pieces in `lean/Pieces.lean`,
generated by `lean/pieces.py`). Every abstract sweep rule of `py/abs/absm.py` is now proved in Lean for general
parameters: carry, drop, wall (also below Y, below M and at the top), WM, O-M0, O-M1, WM1, O-Z, O-top and normalize,
packaged as `astep_sound` in `lean/Step.lean` (pieces in `lean/Pieces2.lean`, generated by `lean/pieces2.py`). Many
plain carries at once (`counter.fast_forward`) are `ff_reach` in `lean/FF.lean`, under `counter.next_special`'s
condition `ffOK`. `python3 py/abs/difftest.py` checks Lean's `astep`, `ff` and `ffOK` against the Python model along
the trimmed run (100,000 events: 20,316 sweeps, 4,999 fast-forwards and 5,000 whole events, no mismatch). A whole
event (`evstep`, `py/abs/fastabs.py`'s `fstep`) and runs of events (`frun_sound`) are in `lean/Run.lean`. From
blank tape: 4,713 steps to the first counter configuration (`lean/Start.lean`, kernel), then 5,000 events to
checkpoint 5000, the start of `halt_evidence.py` (`reach5000` in `lean/Early.lean`, by `native_decide`). Then
`halts_of_hidHyp` in `lean/Final.lean`: the machine halts from blank tape if the hidden part (the items from the cut
item c down) satisfies an invariant with the closure properties `HidHyp` in `lean/ARun.lean`. The real run refutes
the intended invariant: from event 62,084 the hidden part restarts as a fresh counter (previous section), so no
single-counter fuel invariant gives `deliver`, and whether the hidden part ever delivers the arrivals is open. The visible run is replayed in Lean on abstract values (exact, or at least a bound; hidden tokens ≥ 2^28;
`lean/Abs.lean`, `AStep.lean`), every abstract event is proved sound (`ASound.lean`, `ARun.lean`), the run of
4,468,397 events is checked by `native_decide` (77 s with compiled code), and the last two events are `r_wmz` (M
below d1(1,0) becomes I) and `r_haltI`. The hidden-part hypotheses are not known to hold and the planned way to prove them fails, so this theorem does not give a proof. The counter-level accelerator ran to 2.6·10^1067 steps without a halt.
From both starts there is no halt in the first 10^2500 steps (`lean/FarRunA.lean`, `lean/FarRunD.lean`, `native_decide`).
Deciders tried without success: `bbtools.ctl` with windows K = 2..6 (no closed language without halts), `ngramcps`
with widths 2..6, plain and with `-H 2`, `-H 3`, `-U`.

## For later

- Find an invariant in the style of Sk1Class2_v2's `INV` that allows walls: per segment between walls, fuel
  conditions like v >= R + 1 with R counted inside the segment, and a rule for what the overflow of a segment writes
  into the segment above. `py/counter.py` gives the special sweeps to test candidates on.
- From D, classify the rare sweeps near the top (a passed digit with v = 1); they keep happening there.

## Deep exact run

No halt in the first 2.48x10^18 steps: the macro simulator `holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/c/msim.c` with blocks of 4 cells ran
from blank tape to step 2,488,717,087,384,664,057. It is exact, and at this block size it agrees with the
direct simulator after 2,000,010,382 steps (`python3 holdouts/1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---/py/deep.py run 240`, then `verify`).

## Pages

- [`pages/holdouts/1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/explainer.html`](../../pages/holdouts/1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/explainer.html)
- [`pages/holdouts/1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/proof-status.html`](../../pages/holdouts/1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---/proof-status.html)

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---`](../1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA---/README.md): rename A→B, B→C, C→D, D→A, E→E, F→F and exchange left and right; it is this table started in state D, in a mirror

<!-- end of related machines -->
