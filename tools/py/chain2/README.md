# chain2: exact deep runs of two-counter shuttles

`chain2.py` runs a two-symbol machine exactly, far past plain simulation, when its run is a shuttle around a pivot
with one **active** side (whose cells answer the head in a way that depends on their contents, e.g. a counter that
signals a carry by the state it returns in) and one **passive** side (the state the head comes back in after leaving
outwards depends only on the state it left in).

* The active (left) side is memoised by region, hashlife style: region j = the core (cells b-cl .. b+cr) plus
  blocks 1..j of w cells; `oracle(j, contents, q)` runs the region from the head entering its outer edge in state q
  until it leaves there again, with the core's right edge reflecting through the learned responses and recording the
  states sent right as a rope (hash-consed concatenations). Every top-level return is a visit to blank tape at the
  left end (an event).
* The passive (right) side is a chain of finite transducers (`chain.Side`), one per block, each reading the rope of
  states arriving from inside and writing the rope it sends further out.
* Every response the engine assumes is checked. On a failure, the failing symbol is found by bisection, the left side
  is replayed exactly up to it, and that excursion is simulated directly while every boundary's response is learned;
  then the pivot is checked again and the engine continues.
* For a machine whose active side is on the right, run the mirror image (`--mirror`).

`check2.py` compares the tape at every event with `tools/c/tapeat.c`. `passive.py` shows, for every boundary, whether
the side beyond it is passive (from a plain run). `chain.py` is the first version (both sides as transducer chains),
kept because `chain2.py` uses its ropes and transducers; on its own it fails whenever a side signals carries by state.

Results (7 December 2026): see the READMEs of `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` and
`1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB`.

Limits: memory. The ropes the passive side writes are not compressed by powers when its input has no repetition, so a
long event in a late epoch can take gigabytes (the first version, before words were interned by content, stopped near 2.8·10^16 steps on 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC; the mirror run of 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB stopped near 2.3·10^16 until words repeating one block were stored as powers and the left tables were keyed by the core's right-edge answers).

## chain2x.cpp: the same engine in C++ (8 December 2026)

`chain2x.cpp` is a line-by-line port of `chain2.py` (with the parts of `chain.py` it uses and the longrun driver
`lrdeep.py`). Same algorithm, same rope hashes (content interning by polynomial hashes mod 2^61-1 and 2^89-1), same
decisions, so from the same state it produces the same events, cuts and failing-symbol searches; a search hint saved
by the Python engine is picked up by the C++ one. Memory: dense arrays and open-addressing tables instead of Python
dicts. Big numbers are fixed-width (`-DNW=6`: 384 bits, to about 3.9·10^115; overflow aborts, recompile larger).

    g++ -O2 -std=c++17 -o chain2x chain2x.cpp -lpthread
    ./chain2x MACHINE [--mirror] [--cl 4 --cr 4 --w 2] [--tmax T] [--ropecap N] [--memcap B] [--hardmem B] [--guess]
              [--events-out FILE] [--check-ckpt]

Checkpoints (`$LR_CKPT`, else `./ckpt`): `state.txt`, `events.txt`, `cuts.txt` (the last two in lrdeep's format).
`export_state.py SRC DST [--mirror]` converts an lrdeep `state.pkl` checkpoint.

Checks: from a blank tape on the mirror of 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB (`--cl 4 --cr 12`) the events
and cuts files are byte-identical to the Python engine's at 10^12, 10^16, 10^20, 10^26 and 10^36 (to 1.8·10^36:
23 s against 5 min; to 1.3·10^26: 8 s against 82 s), and so are the final tape, head and state. Every event tape
equals `tools/c/tapeat.c` (mirror of 1RB1LD...: 15 to 4·10^8 with cl=cr=4, 19 to 4·10^9 with cr=12;
1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC: 81 to 3·10^9).

## Node cleanup and pivot choice (9 and 10 December 2026)

* Node table: one chunked array of (block, level, previous node) with an index and a free list (about 24 bytes per
  node instead of about 58). `--gcmem B` (default 0.8 x hardmem): above B bytes the engine keeps the left-memo entries
  used since the last cleanup (highest levels first) and the newest ones, up to `--gckeep` (default 0.35) of the memo,
  and frees every node not reachable from them, from the running frames or from the top node. Node ids never reach
  the output: from a cold start to 10^40 on 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC (with up to 58,000 forced
  cleanups, `--gcevery N`) and from the 5.4·10^152 checkpoint the events, cuts and final state are byte-identical to
  the engine without cleanup.
* `--pivwin N`: plain steps counted when a pivot is chosen (default 20000, the old value). `--evcap N`: give up an
  event after N new left oracles, so a wrong pivot ends in the fallback path and a new choice. `--fixb B` forces a
  pivot (experiments). At 3.26·10^163 on 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC the 20000-step samples picked the
  old zone (-5346) although the head spends about 95% of its time near -5940; with `--pivwin 2000000 --evcap 1e9`
  the run continued and passed the next restructure (2.467·10^201) unattended.

## Screen of the F08 family and the shift-overflow counters (10 December 2026)

All 118 open F08 and shift-overflow machines, both orientations, 90 s each: [`screen_f08_so/`](screen_f08_so/README.md).
F08 does not fit; eight shift-overflow counters get new exact records (10^97 to 10^258 steps). No halt.

## Deep right sides, stale answers and the phase at 2.18·10^525 (11 and 12 December 2026)

* The right-chain guard (`chain too long`) is now 2·10^6 blocks (was 5000; it fired near 10^347 with an 11,000-cell
  tape). `--probedepth N` (default 400) bounds the probe recursion.
* `--rhofix N`: after N identical response mismatches in a row, take the observed exit as the block's answer and
  clear the right memos; with N > 0 an unknown answer is first guessed by plain simulation of the current right
  blocks (`plain_rho`), and a halt that follows guessed returns re-checks those answers by plain simulation (at
  5.52·10^427 such a "halt" was an artefact: the same right tape returns in A after 7 steps). At most 512 retries
  per event, a repeated fix counts as a cycle. Every answer is still a guess checked at every use. From 1.48·10^405
  the 8775 shared event times are byte-identical with and without it; all 53 events of a cold run below 3·10^9 match
  plain simulation. Build with `-DNW=40` (numbers up to about 10^770).
* At 2.1848·10^525 on 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC the engine stalled. This was first read as the right
  side ceasing to be passive, but it was a hash collision (see the next section). `spiral.cpp` is a two-sided
  nested-region simulator tried there: exact, no speed-up.

## Hash fix (12 December 2026)

Ropes are interned by (length, h1, h2): polynomial hashes modulo P1 and 2^89-1. P1 used to be 2^61-1. For both
moduli p-1 is smooth, and lengths built from counters are highly composite. When both p-1 divide a length n
(first at n ~ 4.6·10^397 on 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC), B^n = 1 for every base, so every pure
power x^n of that length hashes the same. Then `DD`^N and `EB`^N were merged, and the engine produced phantom deep
excursions. P1 is now the safe prime 2305843009213691579 = 2q+1 and B1 = 1000003^2, which has prime order
q ~ 1.15·10^18. `mul1` is a plain u128 remainder. After the fix, a cold run to 10^40 finds all 694 reference
events, and all 50 events below 3·10^9 match direct simulation.

Debug options added while finding this: `--dumpdir DIR` writes the exact tape at each searched failure, and
`--searchundo` undoes response-table entries learned during a failed search trial. The environment variables
`CHAIN_TRACE`, `CHAIN_TRACE2`, `CHAIN_TRACE3` and `CHAIN_TRACE4` print per-block rope lengths, gallop/bisect
failure reasons, block inputs and power-branch details.

## Faster rope hashing (13 December 2026)

After the hash fix, the restructure at 3.28·10^525 on 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC ran at about 20
events an hour, and about three quarters of the time went into exponentiating hashes for new power nodes x^n
(n around 2^1300). The new safe prime had also made `mul1` a slow u128 remainder. These changes compute the same
values, faster:

* P1 = 2^61 - 2373, so `mul1` reduces by folding the high bits times 2373. Checked against `% P1` on 5·10^7 random
  pairs.
* `cat(r^a, r^b)` takes the hashes of r^(a+b) from the concatenation formula instead of exponentiating again.
* `_pow` computes X.p^n as (B^n)^L when the root length L fits in 64 bits. B^n is memoised over the binary
  prefixes of n, because along a block chain the counts are floor halvings of one another. Other powers are cached.
  Spot checks against direct exponentiation found no mismatch.

From the same checkpoint, the faster engine did 35 events in 8 minutes against 9, with byte-identical event lists.
In the live run, the restructure went from about 20 to 100-200 events an hour and finished. What remains slow in
such a restructure is the failure search: about 300 trials per event over ropes of about 2^1660 cells.

## Direct failure search and the event cap (14 December 2026)

Two changes took 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC from 4.36·10^694 to 6.71·10^1235 steps:

* `--fastsearch` replaces the gallop/bisect over prefixes of the left output with one pass. The right side is a
  chain of streaming transducers, so block k maps each input symbol to a contiguous output segment.
  `Side::find_fail_prefix` runs the chain once. At the first block that throws, `lf` descends the rope to the first
  failing symbol, using memo hits and following at most one state cycle through a power node. `lo_out` then maps
  that offset back through the blocks below, using output lengths and a divmod over the power's cycle. The engine
  rechecks the prefix and iterates if an earlier block fails first. Any inconsistency falls back to the old
  bisection. From a 15,631-event checkpoint every search resolved in two chain runs, and all 15,935 events shared
  with the old engine were byte-identical.
* `--evcap N` already abandoned an event after N new left oracles and re-chose the pivot. Inside the sweep after
  the visit at 1.23·10^946, one event needed a single left oracle about 400 counter levels deep. The highest
  completed level rose by one about every 6.6·10^7 oracles, and nothing in one event can be checkpointed. With
  the old cap of 10^9 it looked like a hang. A small cap moves the run on. Six-minute tests from 1.10·10^1197
  gave 23 events at N = 5·10^6, 65 at 10^6 and 90 at 2·10^5. The live run uses 2·10^5, and normal events need
  about 10^4 oracles.

Build with `-DNW=256` (numbers up to about 10^4932) for runs past 10^2400.

## Archiving old cuts and skipping capped pivots (15-16 December 2026)

Two changes took the run from 6.71·10^1235 to 1.76·10^3033 steps (right-end visits at 1.98·10^1699,
2.03·10^2286 and 1.76·10^3033, no halt):

* `--cutsarchive FILE --cutsmax BYTES` (default 1.5·10^8): `cuts.txt` in the checkpoint is only a log, and past
  512 MiB the project mount refused it, so saves silently stopped. At a save, once the log is larger than
  `cutsmax`, all but its newest ~20 MB is appended gzipped to FILE (gzip members concatenate) and dropped from the
  checkpoint. If a chunk dies before its next publish, a stretch can be archived twice; drop repeated
  (t, message) pairs when reading.
* `--capskip`: in the ninth sweep each committed event (nearly free) came after about 170 attempts at another
  pivot that each hit the event cap, and the engine spent about 90% of wall time on them while plain simulation
  between attempts did the real progress. With `--capskip`, after a cap the next 1, 3, 7, ... (at most 255)
  rounds that pick the same pivot skip the engine and only simulate; the next committed event resets this. Plain
  simulation is exact, so only wasted attempts are dropped. A 4-minute test from event 60,813 gave 12 events
  against 4. `CHAIN_EVTRACE=1` prints one line per attempt with plain and engine wall time.

Build with `-DNW=384` (numbers up to about 10^7398) for runs past 10^4900.

## Archiving old events (20 December 2026)

`events.txt` in the checkpoint holds one line per event with the full step count, so past about 158,000 events
near 10^4916 it passed the mount's 512 MiB limit and saves failed. `--evarchive PREFIX` (with `--evmax BYTES`,
default 3·10^8, and `--evkeep N`, default 20,000): at a save, once `events.txt` would pass `evmax`, all but the
newest `evkeep` events are written gzipped to `PREFIX_<first event index>.txt.gz` and dropped from memory and the
checkpoint (the engine only uses the last event and the count). `state.txt` records the number dropped as
`evbase N`; add it to line numbers in `events.txt`. Each archive file is written whole (via `.part` and a rename),
so a chunk that dies before publishing just rewrites it. Tested on a small checkpoint: the archive plus the
remaining `events.txt` equals the unarchived file byte for byte, and `--check-ckpt` reports the full count.

With it the run went from 1.76·10^3033 to 1.63·10^4920 steps (tenth right-end visit at 3.622·10^4095, no halt).
