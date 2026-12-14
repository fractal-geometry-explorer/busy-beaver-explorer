# huntq: one background halt-hunt queue for the board's orbit entries

Brainstorm item 35 (14 December 2026). The "halts-iff arithmetic orbits" tier of
[`holdouts/ONE_LEMMA_AWAY.md`](../../../../holdouts/ONE_LEMMA_AWAY.md) has 51 entries. For these, a proof needs a new
number-theory idea, and the only other way to settle one is a halt that some run finds. The runs of most of these maps stopped
after a few hours each (see [`../RUNS.md`](../RUNS.md)). Each map got its own longrun job, and each job needed a
thread to relaunch it.

`huntq` keeps all of them in **one** longrun job, `orbit-board-huntq`. Every map keeps its own gmpmap checkpoint
inside the job's `$LR_CKPT`. The runner gives the next slice (900 s) to the map that has had the least queue time. It runs
two maps at a time under `nice 19`, so it uses spare cores only. Nothing about the maps is new: it runs the same
`tools/sweep/maps` modules and the same `gmpmap` engine that `difftest.py` checks against `engine.py`.

| file | what it is |
|---|---|
| `huntq.py` | the rotator (follows the longrun checkpoint contract; `--verify` runs `gmpmap check` on every checkpoint; `--report DIR` prints the table) |
| `mkqueue.py` | builds the job: picks the maps, compiles each module with `gmc.py`, takes each map's newest checkpoint as the seed, and with `--init` registers the job |

## What is in the queue (14 December 2026)

There are 36 machines in orbit-tier entries that have a `tools/sweep/maps` module. Of these, 19 are queued. 18 of them resume
their deepest gmpmap/engine.py checkpoint (10 December gmpmap jobs or the November sweep). One has no saved
checkpoint and starts fresh: `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---`. `mkqueue.py`'s `EXCLUDE`
lists the 17 left out, and why:

- an own hunt or deeper own run: Antihydra (`residue.py`), `1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD`
  (its halt-hunt thread), `1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB` (`c/emap.c`);
- dedicated C or residue runs far deeper than gmpmap would get from a fresh start, whose checkpoints are in other
  formats: the doubling-mod pair (`c/fast.c`, `c/odo.c`, 10^11 operations), four `redmaps.c` maps (1.5·10^7 to
  5·10^7 steps), two `residue.py` walks (4.3·10^9), the four frame maps and `psq.c` (about 10^12 phases);
- `1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB`: round 4 cannot halt before about 10^22 applications.

The other 15 orbit entries (32 machines) have no explicit-map module. They are structural conditions (rounds, zones,
particle systems) or have their own runners: the F10 frame maps, DeepMind step maps, the fold map, the F05 and
RoundGood families. Adding one to the queue means writing its `maps/` module (transcribed from the Lean map, then
`difftest.py`) and rerunning `mkqueue.py`.

A map leaves the rotation when gmpmap reports `HALT` or `stuck`, or when its state passes 40 million bits. A map that
big should get its own job: its checkpoint would be 10 MB or more. A `HALT` is also written to `HALTS.txt` in the
checkpoint and shown in the `PROGRESS` line. Confirm it with `engine.py` from the previous checkpoint before
announcing anything.

## Running it

```
L=/mnt/project-files/tools/longrun/longrun.py
python3 $L run orbit-board-huntq --who "<thread>"          # one 110-minute chunk, background command
python3 $L status orbit-board-huntq                         # PROGRESS line
python3 tools/sweep/gmp/huntq/huntq.py --report /mnt/project-files/jobs/orbit-board-huntq/gen/<newest>   # depth table
```

To change the queue, edit `queue.json` in the job's `src/`. The next chunk picks the change up. A map that is
removed keeps its checkpoint. A new map needs its `.gmb` in `src/` too (`gmc.py`). Generations are published every
30 minutes and two are kept (about 30 MB each).
