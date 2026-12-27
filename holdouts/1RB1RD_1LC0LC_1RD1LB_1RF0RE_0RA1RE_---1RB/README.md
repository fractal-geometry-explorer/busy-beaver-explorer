# 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB

bbchallenge id 148224. One of the six-state holdouts whose halting from blank tape is open (group G07).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RD |
| B | 1LC | 0LC |
| C | 1RD | 1LB |
| D | 1RF | 0RE |
| E | 0RA | 1RE |
| F | --- | 1RB |

## What it does

The same mechanism as 1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC (that README has the shared description and tools),
with longer words. A *visit* is a step at which the head extends the tape to the left in state B; the tape, read
rightwards from the head, is then

    B>0  111  (011111)^n  R  0^inf

a block of 6-cell words that grows, and a region `R` that is transformed by a map independent of `n` (up to the
phase of the block, which has period 3: the length of `R` cycles through three values 2 apart). `R` is a list of
runs of 1s of odd length separated by single 0s:

* a **near zone** next to the block, a few dozen cells of runs of lengths 1, 3, 5, 7, ..., which changes at
  nearly every visit and behaves like a chaotic counter;
* a **reservoir** of runs of exactly five 1s (`111110` words), which the near zone eats slowly: about 7 cells for
  each doubling of the number of visits;
* a **far zone** at the fixed end. Unlike in the sibling machines, the head reaches it long before the reservoir is
  used up: now and then a sweep crosses the whole reservoir, shifts it and changes the far zone. In the 300,000 visits
  after 8,400 this happened 16 times, at visits 8406, 8445, 8454, 8736, 9142, 9621, 10678, 10686, 10902, 16800, 27549,
  57888, 158742, 170205, 268341 and 272566, i.e. more and more rarely.

So there are two counters, one at each end of the reservoir (this is the tracker's "family of five-run tapes").
An **event** is a sweep that comes home in the wrong state: the block becomes fresh reservoir and `n` restarts.
Events so far: after visits 33 (`R` from 35 to 92 cells) and 8,347 (`R` from 95 to 16,724 cells, a reservoir of 2,758
words, at about step 1.2e8). With 16,600 cells of reservoir and 7 cells per doubling the next event is about
2^2400 visits away (the tracker's "2^2800 records" is the same estimate with a slightly smaller rate).

The halting transition is F0, reached only as `D>0 0` moving right: D must find two 0s in a row, and inside the tape
all 0s are single. In the models the halts are at the far end.

## Windows: no halt in 2·10^37 steps, and how the next event may end (25 December 2026)

This machine is the table of `1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA` in a mirror, started in state E, so the zone orbit and the cascade
windows of [that README](../1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA/README.md) apply from this machine's start as well. They had not been run from there.

**Proved in Lean** (compiled evaluation; `SiblingWindow.lean` in that machine's `lean/`): after 10,000 sweeps nothing leaves the word during
the next 3·2^60 sweeps, so there is **no halt in the first 2·10^37 steps** (`H148224.blank_runs_window`). With a longer cut the C program
(`c/window.c` there, trusted) gets to 3·2^76 sweeps, about 10^47 steps.

**The picture after 10,000 sweeps.** The word (read in pairs from the head) has 8,362 cells: a new zone of 32, a stranded block of 8,284 cells of period 3
(the reservoir above) and an old zone of 46 at the far end. In the windows two things grow with the logarithm of the time:

* the *front*, the depth to which the new zone disturbs the block: cell 103 at 3·2^30 sweeps, 199 at 3·2^60, about 3.2 cells per doubling;
* the undisturbed events that cross the block and move the old zone: 40 and 85 by the same times, about 1.5 per doubling.

If this goes on, the front reaches the old zone after about 2^2600 sweeps (the older estimate above was 2^2400), when the old zone has had about 3,900 undisturbed events.
Left alone with undisturbed events, the old zone would let its first event out at the 27,773rd, and that one is a **halt**. So the
disturbance should come first, and the undisturbed forecast does not decide the machine.

**What a disturbed old zone does** (`c/zone_ends.c`, a model). Cut the stranded block to 1, 4, 7 or 10 cells, so that the disturbance arrives at
once, run the new zone alone for one of 60 different times first, and wait for the first event that leaves the old zone. Of 240 runs, **65 end in a halt and
175 in a reset** (after 7,475 to 79,139 events into the old zone, half of them after at most 25,324). So the next event of the real machine looks like a coin with a chance of about
1/4 for a halt. The two events so far were resets. This is a heuristic: the real disturbed stream has crossed 8,284 cells, not 10.

```sh
cd holdouts/1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA/lean && ./check.sh       # SiblingWindow.lean takes about 70 s
LEAN_PATH=$LEANLIB:../../../tools/lean/out:out lean SiblingDump.lean > /tmp/state.txt
gcc -O2 -o /tmp/window ../c/window.c && /tmp/window /tmp/state.txt 130 timeline
gcc -O3 -o /tmp/zone_ends ../../1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB/c/zone_ends.c
/tmp/zone_ends /tmp/state.txt alone
for k in 1 4 7 10; do for i in $(seq 60); do /tmp/zone_ends /tmp/state.txt $k $((i * 1000003)) 3e8; done; done
```

## Status

Open (cryptid-like).

- **Kernel / native_decide:** `lean/Blank.lean`; no halt in the first 2·10^37 steps (`SiblingWindow.lean`, see above).
- **Computed (trusted):** `resetsim` (in `holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/c/`) with `PREFIX=111`
  and the block cut to 10 words agrees with the true run at all of the first 9,000 visits (events at 33 and 8,347);
  from visit 8,400 it runs 4e6 visits (about 3e13 steps) without a halt. `rvis` (same folder) records the depth of
  each sweep: the crossings listed above.
- **Heuristic:** the rate of 7 cells per doubling and the 2^2400 estimate. With the block cut to 2 words at every
  visit from the start (so that reservoirs stay short and events come quickly) the run halts after 24,517 visits
  (after 5,727 if the cut ignores the block's phase); with 3, 4 or 5 words there is no halt in 2e7 visits. So events
  can halt in this family; whether the real ones do depends on the state of both zones when the reservoir runs out.
- **Not proved:** that halts happen only at the far end (`py/fctl.py` of the `..._1RA1RF_---1RD` sibling finds no
  closed language for this machine with parity windows up to 8 cells).
- **Open:** the law of the two zones, and whether an event halts.

```sh
gcc -O2 -o resetsim holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/c/resetsim.c -I tools/c
PREFIX=111 ./resetsim 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB L B 011111 10 1 9000 check
PREFIX=111 T0=8400 ./resetsim 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB L B 011111 10 1 4000000
gcc -O2 -o rvis holdouts/1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---0RC/c/rvis.c
./rvis 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB L B 111 011111 10 3 8400 300000 60 | awk '$3 > 10000'   # crossings
./rvis 1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB L B 111 011111 2 3 1 20000000 0 | tail -1              # small block
```

## Next steps

Describe the far zone's rule at a crossing (it is hit only 16 times in 300,000 visits, so its law may be simple) and
the near zone's rule in terms of run lengths; the event happens when the two meet.

## Pages

- [`pages/holdouts/1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB/explainer.html`](../../pages/holdouts/1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB/explainer.html)
- [`pages/holdouts/1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB/proof-status.html`](../../pages/holdouts/1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RD_1LC0LC_1RD1LB_1RF0RE_0RA1RE_---1RB/lean/check.sh
```

<!-- related machines: written by holdouts/related.py -->

## Related machines

Other holdouts of the list of 608 that are tied to this one. The comparison of tables is exact; everything about runs was checked on the first 10^7 steps of each machine and is an observation, not a proof (`holdouts/related.py`, `holdouts/related.json`).

**Same table as the machine below, started in another state.** Renaming the states as shown turns this machine's table into the other one, the halting transition included. The other machine starts in its own state A, which is not this machine's A: its run from blank tape is the run of this table started in another state. These are different runs: in the first 10^7 steps of each, no configuration of this machine's run occurs in the other, even up to a shift of the tape. So each of these holdouts is its own halting question, and settling one does not settle another.

- [`1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA`](../1RB0RB_1LC1RA_1LF0LD_0LE1LD_1LA1LC_---1LA/README.md): rename A→E, B→A, C→B, D→C, E→D, F→F and exchange left and right; it is this table started in state B, in a mirror

<!-- end of related machines -->
