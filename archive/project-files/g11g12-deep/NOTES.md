# Deep tapes of 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC and 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB (leads-50-20261207 item 28)

Thread "Decode deep tapes of G11 and G12 machines", 7 Dec 2026.

## Premise check
blockjump does NOT reach far on either machine (sweep2: 10^7.81 and 10^7.78 in 120 s); the item's "deep tapes are
free" does not hold for these two. slicememo (tools/c/slicememo.cpp) is about linear: 1e9 steps in 37 s (fix16).

## 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC: the tick (epoch from step 2,554,963; pivot = lo+50)
Tick start: head at cell lo+50 in state A reading 0 (every such visit is one tick).
* Inner left counter: 6 digits in cell pairs (11 = 1, 00 = 0) going left from the pivot, LSB next to the pivot.
  It is a LAZY FIBONACCI counter (no two adjacent 0 digits, weights 1,2,3,5,8,13 LSB first), +1 per tick,
  13 states 010101 .. 111111 (values 20..32), then a carry out and reset to 010101 (rows2.py).
* Then a fixed separator pair (1,0) ('xy'), then an upper left counter in pairs, again lazy Fibonacci reading,
  which gains 3 or 4 (Sturmian pattern, mean ~3.23) per inner overflow (every 13 ticks) - numeration of the
  upper counter relative to ticks still to be pinned down (rows4.py output).
* Right counter: binary, bits at cells pivot+5+6k ('#' = 1), LSB nearest. It gains +1 exactly on the ticks where
  the inner left counter's lowest digit was 0 before the tick (i.e. ~1/phi of ticks), so per inner cycle of 13
  ticks it gains 8: the overflow adds a Fibonacci number to R.
* One-way coupling: replacing the whole right part by the right part from another time leaves the left part's
  evolution identical for 2000 ticks (coupling.py). So the left side is autonomous and drives the right side.

## Scripts here
tm.py (simulator), base.py (most frequent A0 cell), turns.py (turning points), rows*.py (tape at tick starts),
coupling.py (L independence of R), ev148_4.5e8.txt (tmrun at C L events to 4.5e8).

## chain.py (first engine, 7 Dec) - fails
Both sides as chains of transducers with constant responses: on 1RB1LC... the LEFT blocks answer content-dependently
(entered in C they return D or F: the carry signal), so almost every chunk fails. The RIGHT side never failed.
Next: chain2.py - the left (active) side as a hashlife-style oracle on nested regions (core + blocks 0..j), keyed by
contents, "run until the head leaves region j outwards"; the right (passive) side stays a transducer chain fed with the
rope of states the left system sends it. Top-level oracle returns = frontier visits = the overflow events.

## chain2.py (works) - 7 Dec
Exact engine: left (active) side memoised by region (core + blocks 1..j, "run until the head leaves region j
outwards"), right (passive) side a chain of transducers fed with the rope of states the left system sends.
Unknown or changed right responses: the failing symbol is found by bisection, the left side is replayed exactly up to it,
and the excursion is simulated directly while every boundary response is learned (dlearn); then the pivot is checked
and the engine continues. Memory bounded by flushing ropes+memos past 1.5M ropes.
Checks: check2.py compares event tapes with tools/c/tapeat.c: 40/40 to 3e9 (148028), 16/16 to 4e8 (97431, mirrored),
and the event at 75,515,201,517 (after the 7.55e10 restructure) identical to C.
* 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC: 1.8e16 steps in ~4 min. Restructures (z falls) found at about
  442,725,652 / 75,515,172,975 (both known from C) and NEW at 2,119,016,897,522 and 2,948,226,508,301,309.
  The pivot moves left at each restructure (b = -239, -246, -403, -522 relative to the start cell).
* 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB: run on the MIRRORED machine 1LB1RD_1RC0LE_1RA1LC_0RC0RA_0LF0LC_---0LB
  (its original right side is the active one); --cl 4 --cr 12; 3.7e15 in a minute.
  passive.py (original frame, around step 1e8): responses are content-independent left of boundary ~64 and right of
  ~96; only the middle ~33 cells (the drifting window) are active.
Long jobs (owner = this thread): jobs/<machine>-chain2-deep for both; results in gen/*/events.txt, cuts.txt.

## State at end of 7 Dec session
* Patch queued: merge-train/incoming/item28-chain2-deep.patch (tool + both READMEs/status/pages + recent.d).
* Job 1RB1LC...-chain2-deep STOPPED: at 2.8e16 one event needed >10 GB (right-side ropes uncompressed). Fix before
  rerunning: compress the passive side's output (e.g. process the rope piecewise and flush, or port to C++).
* Job 1RB1LD...-chain2-deep (mirror) published 2.3e16; a watchdog kills it above 7 GB.
* Open: weights of the upper left counter of 1RB1LC..., the restructure (epoch) map, Lean statements of the
  counter laws.

## 7 Dec, later: v3 engine
Words interned by content + powers for words repeating one block (chain.py Ropes.rt/rc); left memo keyed by the
core's right-edge answer map (rver); missing core answers guessed by probing and checked; replays call the memoised
oracle; per-pivot caches; lrdeep memory cap (flush tables when RSS grows 1.5 GB past the last flush, >4.5 GB).
Jobs *-chain2-deep-v3 (owner this thread): 1RB1LC... 4.0e47 (restructures ... 5.354e23, 7.508e31, 5.912e38),
1RB1LD... (mirror) 2.9e38. Patches queued: item28-chain2-1e39, item28-chain2-97431-1e38 (apply in that order).

## 7 Dec, 12:45Z: chunk 2 results (v3 jobs)
* 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC: no halt to 6.93e67. Pivot moves (b, first t): -239 4.43e8, -246 7.55e10,
  -403 2.12e12, -522 2.95e15, -745 5.35e23, -1014 7.51e31, -1229/-1313 5.91e38, -1650/-1802 3.98e47 (flip again at
  1.41e48), -2427 6.72e67. log10(t)/|b| drifts slowly 0.032 -> 0.028, no clean law yet.
  Past 6.7e67 events come slowly (tape grows 2 cells per event, step increments grow ~1.618x per event = Fibonacci).
* 1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB (mirror): no halt to 1.14e47.
* 13:25Z: 148028 sat 40 min on one event past 2.7e68 (profile: Ropes.pow/_geo during the bisection of a failing
  right symbol). chain.py now computes _geo with builtin pow and an inverse cache (same hash values, 2.6x) and caches
  pow(x, n). check2 to 3e9: 20/20 equal. Copied into both jobs' src for the next chunk.
* 14:55Z: galloping search for the failing symbol in chain2.step_engine (the stuck event now 10 min instead of >1 h).
  Reach 148028 2.796e88 (pivot -3258 at 2.796e88, tape 3332), 97431 9.96e49 (tape 833, +20 cells per re-cut).
  Patch queued: item28-chain2-deep-evening.patch (after the two earlier item28 patches).
* 16:10Z: 97431 sat >1 h at 9.96e49: the event needs ~2.1M left oracles, more than the 1.5M rope cap, so every
  flush threw away the work. Offline replay with rope_cap 6M: event done in 270 s, reaching 4.67e56. lrdeep now takes
  --ropecap and --memcap; the 97431 job runs with --ropecap 4e6 --memcap 8e9 (job.json edited).
* 17:50Z: 97431 chunk OOM-killed at 12.9 GB: the rope cap is checked only at event start, and each event needs
  ~2-2.5M new oracles (the left memo is keyed by rver, which changes every event, so nothing carries over). Now
  --ropecap 2.5e6 --memcap 6e9 (peak ~6 GB), and the pow cache in chain.py is bounded (200k).
  Better fix to do: let left memo entries survive an rver change when the answers they used did not change.
* 18:30Z: chain2.py now keeps the left-memo version when the core map only grows (grow_rho/vmap; check2 passes on
  148028 to 3e9 and mirrored 97431 to 4e8; pre-change copy chain2_pre_vmap.py). It does not help 97431 much: each
  event still needs ~2M new oracles (the region contents change every event). Not installed in the jobs.
  97431 with --ropecap 2.5e6 --memcap 6e9 reached 4.7e60 at 18:25Z; 148028 at 7.5e109.
* 19:05Z: tried locate() (find the failing symbol by walking the word's own tree, running sub-words from
  intermediate blocks): passes check2 on both machines but was not faster on the 7.49e109 event of 148028 (>25 min
  without finishing, while the live galloping run finished that event in ~100 min). chain2.py restored to the job
  version; experiment kept as chain2_vmap_locate_experiment.py. Risk: an event longer than a chunk (~110 min) would
  repeat forever; it would need an in-event checkpoint.
* 21:10Z: both v3 jobs STOPPED (longrun stop). 148028 at 2.87062e114 and 97431 at 1.88388e61 each sit on an event
  that takes longer than a chunk (>110 min: 148028 in the failing-symbol bisection through ~1400 right blocks;
  97431 needs >2.5M left oracles per attempt, more than memory allows with this Python engine). Restarting
  would repeat the same stretch forever. To go further: an in-event checkpoint, a leaner rope store (C++ port),
  or learning answers without the exact top-level replay. `longrun.py retry <job>` resumes from the checkpoints.
* 21:25Z: mid-step checkpoints. lrdeep saves the engine's learned state (pivot b, core answers, right-chain
  answers: st['eng']) and the failing-symbol search state (st['search'], keyed by t, b, h, q and the word's
  content hash); a new chunk rebuilds the cut from the tape, restores those, starts directly in the engine
  (run(start_engine=True)) and resumes the search where it stopped. Save interval LRDEEP_SAVE_S (default 240 s).
  Test: 148028 killed 14 times at random 6-15 s with 2 s saves gives the same 519 events as an uninterrupted run;
  hints are picked up on resume. check2 to 3e9: 20/20. Both jobs retried and relaunched with it.
  Pages patch queued: item28-chain2-deep-night.patch (2.8e114, 1.8e61).
* 22:20Z: 97431 crawled (~1e5 steps per 5 min): every attempt failed at the first symbols and, with the 2.5M rope
  cap, recomputed ~2.5M left oracles to learn one answer. chain2.step_engine now runs dlearn for 20000*2^streak
  steps (cap 2e7) after each early failure (p < 64), and the job uses --ropecap 5e6 --memcap 7e9 so tables survive
  between attempts. Offline: 1.88e61 -> 6.97e61 (one event, 108 handled failures) in ~5 min. check2 mirrored 16/16.
* 22:50Z: 148028 at 2.87e114 fails again and again with "rho unknown R block ~1345..1348", i.e. at the far right end
  of the tape (the right side grows by a block, each new block needs one exact replay plus a full failing-symbol
  search of a ~2^372-symbol word). Progress is now saved between and inside these searches. Idea not done: learn
  the responses of the last few right blocks ahead of time by direct simulation into the blank region.
* 00:00Z (8 Dec): checked guesses for unknown right responses (chain.py Side.guess, lrdeep --guess): when an answer
  rho[k][q] is unknown, guess it by probing the present contents; block k+1 checks every response it is assumed to
  give when it processes the symbol, so a wrong guess ends in Trouble and the usual exact replay. check2 passes on
  both machines with GUESS=1. On the 148028 state at 2.87e114 (stuck for hours growing its right end) it reached
  1.02e117 in 9 minutes (13 events). Both jobs now run with --guess (97431 from its next chunk).
* 00:40Z: 97431 with --guess was OOM-killed at 10.2 GB in its first attempt after restart; 97431 runs without
  --guess again (148028 keeps it). New memory guard: chain2.oracle checks RSS every 50k oracles and gives up the
  attempt above hard_mem (lrdeep --hardmem, default 1.3*memcap; 97431 job: 8e9). Active from the next chunk.
* 01:00Z: 97431 OOM-killed again without --guess (one attempt at 4.50051e64 needs > 8-10 GB). Job STOPPED to
  avoid a crash loop; it needs a leaner engine (C++ port of chain2). 148028 keeps running with --guess.
* 01:10Z: memory per left oracle in the Python engine ~1.3 KB (memo entry ~270 B, nodes+ninfo ~370 B, rope ~600 B
  incl. ix and bigint fields). Packing keys in Python would save <20%. 97431 at 4.5e64 needs >8M oracles in one
  attempt, so the real fix is a C++ port (est. ~100 B per entry and much faster). Port plan: Ropes (u64 h1, 128-bit
  h2 mod 2^89-1, 512-bit fixed len/count), Side (chain of transducers with memo per block), left oracles, dlearn,
  galloping search, warm state import from state.pkl (export via a small Python script).
* 01:40Z (thread "Port the deep-run engine to C++"): C++ port done: g11g12-deep/cpp/chain2x.cpp (+ export_state.py,
  state.pkl -> state.txt). One-to-one port of chain2/chain/lrdeep, same hashes and decisions: from scratch on the
  97431 mirror (--cl 4 --cr 12) events.txt and cuts.txt byte-identical to Python at 1e12..1.8e36, 10-13x faster;
  event tapes equal tapeat on both machines (97431 mirror 15+19, 148028 81 to 3e9). New job
  jobs/1RB1LD_1LC0RE_1LA1RC_0LC0LA_0RF0RC_---0RB-chain2x-cpp (owner: that thread), seeded from v3 gen 116 (4.50e64);
  the old -v3 job stays STOPPED. First chunk: past 6.6e64 at ~2 GB RSS (Python needed >8 GB here).
  --guess is implemented too (148028 could move to it later; not tested against Python with --guess yet).
  Patch queued: merge-train/incoming/item28-chain2x-cpp.patch (tools/py/chain2/chain2x.cpp, export_state.py, README).
* 04:00Z (thread "Port the deep-run engine to C++"): job ...-chain2x-cpp with --ropecap 1.2e7..1.4e7 (memcap 9e9,
  peaks ~12 GB) ran 4.50e64 -> 3.24e96 (62 events) in ~2.3 h, no halt. STOPPED: busycoq PR #136 (Havrilla, unmerged,
  compiles here) proves this machine halts; its certificate tracks the Mode-A counter only mod 2^k and gives no step
  count, so the halt time is unknown and not known to be within reach. `longrun.py retry` resumes it (job.json now
  builds with -DNW=8, 512-bit numbers, to 1.3e154). The default --ropecap 1.5e6 thrashed (tables flushed every attempt).
* 04:30Z: 148028 at 5.539e122 is in a Fibonacci stretch (each event adds 1.618x the last, ~1e97 now; ~120 events to
  catch up), ~0.5 events/min, time in the left oracles. Its RSS is now ~6 GB: never run test replays beside it
  (a side-by-side test OOM-killed the job once at 04:20Z; it resumed from its save).

## 8 Dec 23:50Z — right-side memory guard
148028 at 5.38e149 (event 2688): RSS climbed to 12 GB inside Side.process (engine mode, one event), where the
oracle() guard never runs. Added a check every 200k Side.process calls (chain.py, CHAIN_HARD_MEM env, default 12.5e9 after a later change;
9.5e9) raising Trouble('memory guard (right side)'); step_engine then drops Rs.memo before the failure-point
search (an earlier failure point is safe: replayed exactly). Backups chain_pre_procguard.py, chain2_pre_procguard.py.
Copied into jobs/...-v3/src; takes effect at the next chunk.
9 Dec 01:35Z: right-side guard default raised to 12.5e9. Events near 5e152 need more than the default left caps
(memcap 4.5e9, hardmem 5.85e9): the left rebuild tripped the oracle guard and started over. Job command now
`--guess --memcap 8e9 --hardmem 11.5e9` (machine has 15.6 GB).
9 Dec 02:15Z: Python v3 job STOPPED for good at 5.43e152 (event 2702): the event needs > 11.5 GB in Python and the
left rebuild looped (flush at the guard, rebuild, flush). Moved to the C++ engine:
  job 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC-chain2x-cpp (owner this thread), seeded from v3 gen 441 via
  export_state.py, build -DNW=12 (768-bit numbers; NW=8 would overflow at 1.3e154), --guess --ropecap 1.2e7
  --memcap 9e9 --hardmem 1.2e10. Sources in g11g12-deep/cpp148/.
  Checks: (1) C++ --guess and C++ without --guess from gen 441 give byte-identical events.txt and cuts.txt
  (4 new events, to 5.26e153, ~2.5 min, 4.4 GB). (2) Cold start to 1e25 with --guess: Python chain2 and chain2x give
  identical events.txt (335 events, t=1.47307e25). The production v3 list has one extra early event (444872,
  older engine bookkeeping); the other 334 coincide.

## 2026-12-09 — 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC: C++ run stopped at 3.26e163 (memory wall)
- chain2x (NW=13, --memcap 9e9 --hardmem 11e9) went from 5.43e152 to t=3.25766e163 (events 2840, cuts 316), no halt; new restructure at 3.258e163.
- The first event of the new epoch needs >11 GB (~115M oracles, ~57M memo entries): every attempt trips the memory guard, full flush, retry from scratch -> thrash. Job stopped (longrun stop).
- Options: partial/LRU eviction of the left memo instead of full flush (keeps work between attempts), a bigger-memory machine, or algorithmic change.
- Later 9 Dec: compact left memo (pooled step limbs, chunked FlatMap; identical events/cuts/state on a 6-event test from 5.43e152; memo bytes 2.5x smaller) let the stuck event hold 107M memo entries / 94M nodes before the guard — still not enough.
- Then: on the guard, drop only the left memo and continue (memo_drops). Nodes then grew to 188M (11 GB) with memo empty -> guard again. The event needs more than ~190M hash-consed nodes; next step would be node GC (rebuild only nodes reachable from the live state) or a bigger machine. Job stopped again. Sources: cpp148/chain2x.cpp (new), chain2x_pre_compact.cpp (old).

## 2026-12-09 evening (thread "Resume the G11/G12 deep run") — node cleanup, and the real cause of the 3.26e163 stall
- chain2x.cpp (cpp148/, old copy chain2x_pre_gc.cpp): node table rewritten as NodeTab (chunked NInfo array + index
  slots + free list, ~24 B/node instead of ~58 B). Node cleanup `gc()` when RSS > --gcmem (default 0.8*hardmem):
  keep left-memo entries hit since the last cleanup (highest levels first, half of --gckeep, default 0.35 of the memo)
  plus the newest entries up to --gckeep, then mark nodes reachable from kept entries, `top` and the live frames
  (run_level/oracle frames register their node ids on a pin stack) and free the rest. Node ids never reach the output.
  Test knob --gcevery N forces a cleanup every N oracles.
- Checks (events.txt, cuts.txt, state.txt byte-identical to the pre-gc engine): cold start to 1e40 with --gcevery 997 /
  5000 / 211 (11.8k, 1.4k, 58.7k cleanups); warm from Python v3 gen 441 (5.43e152) to 5.26e153 with --gcevery 3e6
  (150 cleanups, 4 events).
- With cleanups the stuck event ran for 30 min at a steady 4 GB (memo 94M -> 33M, nodes 82M -> 29M per cleanup) but
  showed no progress. Direct simulation of 4e9 steps from the stuck state (diag: plain C sim) shows why: the head spends
  ~95% of its time at cells -5990..-5900 and only ~1% near -5346. The pivot chooser (20000-step windows) kept picking
  b = -5346 (alternating with -5942), which leaves the new active zone ~300 levels deep inside the left side: every
  oracle above that level is new. So the event was not hard; the cut was wrong.
- New option --fixb B (always use pivot B; a saved cut at another pivot is ignored at load). With --fixb -5942:
  2840 -> 3347 events in 12 min, Fibonacci stretch (step increments x1.618 per event, 1.76e128 at event 3346), RSS < 5 GB.
- Job ...-chain2x-cpp now runs with --fixb -5942, NW=16 (to ~1e308). Owner: "Resume the G11/G12 deep run".
  CAVEAT: at the next restructure the active zone moves left again and the fixed pivot will be wrong; then either
  update --fixb (find the zone with a short direct simulation histogram) or give choose() a longer window.
- 10 Dec 00:40Z: the fixed pivot replaced by two generic options: --pivwin N (count N plain steps, not 20000, when
  choosing a pivot; from the 3.26e163 state 1e6 steps already pick the -5942 zone) and --evcap N (give up an event
  after N new left oracles, so a wrong pivot ends in the fallback path and a new choice instead of an endless event,
  which with node cleanup would never hit the memory guard). Tested from the stuck state with warm b=-5346:
  --evcap 5e7 bails out once, re-chooses -5942, events 2840 -> 3135 in 3 min. Defaults unchanged (old behaviour,
  1e40 regression identical). Job: --pivwin 2000000 --evcap 1e9, NW=24 (to ~1e462). Run passed 2.4e196 at 00:17Z.
- 10 Dec 06:25Z: confirmed this thread is of the "background dies at turn end" kind (turn ended 05:30, heartbeat stopped
  ~05:34). Run at 1.23e284 (events 5025). Relaunched and held with `longrun.py wait`.
- 10 Dec 07:28Z: twelfth restructure at 1.874e295 (tape ~10,716 cells, pivot -7853 -> -10664), handled automatically.
  log10 of restructures now ... 163.5, 201.4, 295.3. Build switched to NW=40 (~1e770) for the next chunk.
- 10 Dec 08:20Z: NW=40 chunk OOM-killed (ropes ~1.6 KB each with 320-byte numbers). Now NW=32 (~1e616), --ropecap 6e6 --memcap 8e9.
- 10 Dec 10:30Z: chunk OOM-killed at 14 GB inside a failing-symbol search (right memos 6.4M entries + 7.4M ropes; caps were only checked at event start). New --rsmem B: clear the right memos inside Side::process when RSS > B (pure cache; 1e40 regression with 174 drops identical). Job: --ropecap 4e6 --memcap 7e9 --rsmem 8e9.
- 10 Dec 11:10Z: rope big numbers (lengths, power counts) moved to a limb pool (RNode 72 B instead of ~330 B at NW=32; ropes 3x smaller already at NW=13). Byte-identical: cold 1e40 and warm 5.43e152 -> 5.26e153 (NW=32). Job back to --ropecap 1.2e7 --memcap 8e9 --rsmem 8.5e9.

## 2026-12-10 21:20Z: right chain cap
Around 1e347 the right side passed 5000 blocks (tape ~11,000 cells) and every event failed with "chain too long"
(Side::run guard `k > 5000`). Raised the guard to 2e6 (pure safety guard; the loop over k is iterative, recursion
is bounded by probe depth 400 and rope depth, so outputs are unchanged wherever the old cap did not fire).
Backup: cpp148/chain2x_pre_chaincap.cpp. Now each event fails once on "rho unknown R block ~5012+" (a new block
per event) and is resolved by search; about 15 events/hour, ~3 decades/hour.

## 2026-12-11 03:10Z: fourth restructure at ~4.197e377
Between 3.20e377 and 4.197e377 the engine flushed, re-chose the pivot (now -14259; head at -14263) and logged
~355 quick events at t~4.197e377, each extending the event coordinate by 2 (14358 -> 15066). Tape ~12,047 cells,
spanning from -15011. rhochg=5517. log10 of restructure steps so far: 163.5, 201.4, 295.3, 377.6. No halt.
Machine restarts at ~00:05Z and ~00:34Z killed two chunks; both resumed from checkpoints (verify passed).

## 2026-12-11 04:40Z: restructure sweep table (from events.txt)
Each restructure = a streak of events at the same t (event coordinate +2 each). digits(t) : streak length
16:14  24:52  32:91  39:122  48:165  68:264  89:362  123:527  164:721  202:898  296:1348  378:>=1148 (ongoing).
Ratio of successive digit counts ~1.23-1.46 (mean ~1.33); streaks grow ~1.3-1.5x. Next restructure expected
near 10^500, the one after near 10^650-700, which exceeds NW=32 (~1e616): bump NW to 40 before ~1e600.

2026-12-11 10:20Z: the 378-digit sweep finished; streak length in table above (last line). Fibonacci growth resumed (6.6e377 at 10:28Z).

## 2026-12-11 14:30Z: --rhofix N
Around 1e401-1e405 single events failed dozens of times with the same "response R block k: D->A, assumed 3":
the right rho entry for block k-1 is stale, and plain stepping (dlearn, 10M steps) cannot reach block ~5800 to
relearn it. New option --rhofix N: after N identical consecutive response mismatches, set inner_rho(k)[q0] to the
observed exit and clear the right memos. Sound for the same reason probe guesses are: every rho value is still
checked against the observed exit wherever it is used. Log lines "rhofix at t=..." go to cuts.txt like rho changes.
Test from gen 462 (1.48446e405): default/--rhofix 3 reached 2.95e407 in 12 min; --rhofix 1 reached 5.52e427 in
2 min (12 fixes); the 8775 shared event times are byte-identical. Cold 1e40 with --rhofix 2 identical to old engine.
Job now runs with --rhofix 1. Backup: cpp148/chain2x_pre_rhofix.cpp.

## 2026-12-11 15:50Z: stale right rho, plain_rho, NW=40
At 5.52e427 the event failed with "rho unknown R block 6027": probe gave "halt in probe" (E at block 6028),
and after guess-filling the chain reported "halt" in an excursion at block 6032 AFTER two outward trips whose
returns came from cached rho[6032] values. Direct simulation of the same right tape (diag2/probe.c) from block
6028 or 6033 in state E returns in A after 7 steps, so the halt was an artefact of stale cached rho entries
(probe trusts cached deeper rho). Not a halt.
Engine changes (all guarded by --rhofix > 0; rho values remain guesses checked by the response checks):
 - Side::plain_rho(k1,q,lim): exact plain simulation of the current right blocks from block k1 in state q.
 - probe failure -> guess = plain_rho (20M steps), else neighbour/self.
 - "halt" in an excursion after outward trips -> recompute those rho[k] entries by plain_rho; if any changed,
   clear right memos and retry the event.
 - fix_streak: at most 64 rhofix/halt-fix retries without a committed event, then the normal exact search
   (cold start otherwise cycled forever between rho values).
Tests: from 5.52e427, reached 2.18e525 in 3 min (then a long left-side oracle). Cold to 1e40: event list differs
from the old engine (different pivots/logging) but 696 shared events, and all 53 events below 3e9 match direct
simulation (col2 = span-1, head at leftmost cell, state C). Build switched to -DNW=40 (~1e770).
Backup: cpp148/chain2x_pre_plainrho.cpp.

## 2026-12-11 16:30Z: right-side cascade at 2.18e525
The event after 2.1848e525 hits stale responses in a long run of neighbouring blocks, walking inwards
(7097 D->C, 7096 E->C, 7095 B->C, ... period-3 entry states, all exits C). plain_rho on the pre-run blocks still
gives the old value (the blocks change during the run), so a window refresh does not help (kept as
rho_window, disabled). Fix: allow up to 512 rhofix retries per event (was 64) and reset the counter after each
exact search. Test: 1675 fixes in 8 min, down to block 5557 and continuing. Looks like a carry through the whole
right side, possibly the next restructure (predicted near 1e500).

## 2026-12-11 17:30Z: new phase at 2.1848e525, engine stalls
The carry went through every right block down to block 0 (~7100 rhofixes). After that the chunk thrashed
(600k rhofixes, constant cycles) and crashed: every log() line appends the whole tape RLE to cuts.txt, which
reached 13 GB (bad_alloc, publish "File too large"). Fixed: rhofix logs only the first 20, a repeated fix within an
event counts as a cycle and stops fixing until the next commit/search (rhofix=fixes/guesses/cycles in report).
Direct simulation (4e9 steps from the gen-474 state): head stays in -14341..-13974, mostly at -14256/-14272
(pivot -14259). Right side now looks different: runs like 1^13 0 1^7 0 1 0 1^29 ... with single 0 separators,
up to 1^59 at the far end. Left side near the core: irregular 0^2-separated runs (1^2..1^18).
Progress test from gen 474 for ~6 min: old engine (no rhofix) +2.6e96 steps; rhofix engine +2.8e64. Both
negligible vs 2.2e525: the engine is effectively stalled in this phase. Job set to --rhofix 0 for now.

## 2026-12-11 17:50Z: the phase after 2.1848e525 looks chaotic
Direct simulation from gen 474 (diag/snap.c, snapshots of -14400..-13950 every 2.5e8 steps for 3e9 steps):
the ~120 cells left of the pivot (0^2-separated runs 1^2..1^24) and the ~200 cells right of it (single-0
separated odd runs 1..1^31) are rewritten irregularly all the time; no visible counter or period. Head stays in
-14341..-13974. The nested-block memo cannot compress this, so chain2x makes ~1e96 steps per 6 min here.
Job stopped at gen 474+ (t=2.1848e525, events 9339) pending a decision.

## 2026-12-12: the phase after 2.1848e525 is not chaotic, but both sides are active (thread "Resume the G11/G12 deep run")
- Per-cell change counts over 1e10 plain steps from gen 478 (spiral/chg.c): left of the pivot (-14259) they grow by
  about phi (1.618) every 2 cells (1,1,2,2,3,3,4,4,6,6,10,10,17,17,27,27,45,45,71,...), right of the pivot they halve
  every ~6 cells. So: a Fibonacci-rate structure on the left (even runs 1^2k separated by 00) and a binary-rate
  structure on the right (odd runs separated by single 0), both rewritten near the pivot.
- Tape is cells -19269..58 (15139 ones). Left end is ~5010 cells from the pivot: phi^2505 ~ 1e523, consistent with the
  next frontier event needing ~1e522+ more steps. Plain simulation cannot get there.
- Why chain2x stalls: its right side is assumed passive (response rho(s) independent of contents). Near the pivot the
  right responses now depend on contents (rhofix run: 'response R block 0: B->C' flips thousands of times).
- Tried a two-sided nested-region simulator (spiral/spiral.cpp: R_n = R_{n-1} + one cell on side pattern[n],
  memoised run-until-exit). Exact (matches plain simulation, 0 cell mismatches, up to 1.37e9 steps), but no
  acceleration: ~200-650 steps per memo entry for every side pattern tried (LR, LRR, LLR, LRRR, LRRRR). The two sides'
  low parts do not recur together, so hashlife-style memoisation cannot compress this phase.
- Run parked at gen 478 (t=2.1848e525, events 9339).

## 12 Dec (later): the "chaotic phase" was an engine hash bug, now fixed
- The 12 Dec "two active counters" diagnosis is WRONG. Plain simulation from engine dumps shows every right excursion enters in B and returns in A.
- Cause: rope hashes mod 2^61-1 and 2^89-1. Both p-1 are smooth, and at counter-derived lengths n ≈ 4.577e397 both p-1 divide n, so B^n ≡ 1 and every repeated word x^n hashes alike ("DD"^N collided with "EB"^N). This is independent of the base.
- Fix: P1 = 2305843009213691579 (safe prime 2q+1), B1 = 1000003^2 (order q). Verified: a cold run to 1e40 matches the reference, 50/50 events below 3e9 match direct simulation, and --check-ckpt passed.
- With the fix, from gen 478 (t=2.18e525), the first right-end visit is at t=3.27966e525. The right end grows 58→59 and is followed by a restructure sweep (events 9339→9681). No halt.
- Job: longrun 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC-chain2x-cpp2 (the old -chain2x-cpp job is stopped). The merge-train item28-chain2x-525 text is outdated and needs superseding.

## 13 Dec 01:30 UTC: paused in the 3.28e525 restructure sweep
- Job -chain2x-cpp2 is STOPPED (reversible: `longrun.py retry` then `run`). Last generation 198 at t=3.27966e525, events 11,301, J≈1990.
- The sweep made about 1,620 events in about 18 h and slowed from ~10 events per 2 min to ~20 events per hour. Every event fails one right-side response check ("response R block k: D->A, assumed 3"), with k rising by about 15 per event (6256 at 00:06). Each failure costs a gallop/bisect search. --rhofix does not help, because the failing block changes every event.
- Waiting for the user to choose: keep running, park, or study a speed-up.

## 13 Dec 03:00 UTC: 3.9x faster hashing, run resumed
- Profile of the sweep: about 75% of the time went to exponentiating rope hashes for new power nodes (x^n with n ~ 2^1300). The safe-prime fix had made mul1 a slow u128 % P1.
- Changes in chain2x (engine/chain2x_fasthash.cpp, now the job's src):
  - P1 = 2^61 - 2373, so mul1 folds by 2373.
  - Cached r^n.
  - cat(r^a, r^b) gets its hashes from the concatenation formula instead of exponentiating again.
  - _pow uses (B^n)^L when the root length L fits in 64 bits, with B^n memoised over binary prefixes of n (along a block chain the counts n are floor halvings).
- All of these are exact identities. Spot checks of the memoised B^n against direct pow found no mismatch, and the fast mul1 matched % P1 on 5e7 random pairs.
- Result: from gen 198, 35 events in 8 min against 9 before. The event lists are byte-identical where they overlap.
- In the live run the sweep went from about 20 events/h to 150-200 events/h, falling to about 100/h by 05:30 UTC as the right chain grows.
- Next lever, not done: the failure search. One measured event needed 308 bisect trials over a rope of 2^1663 cells, 9.9 s in total, while the rest of that event took 0.05 s. A descent over the rope tree that keeps block states, so trials hit the memo, could cut this a lot. A second engine next to the job ran out of memory (16 GB machine), so measure only while the job is paused.

## 13 Dec 10:30 UTC: out-of-memory kills in long searches; restart in place
- Past 1e613 a single failure search grew the ropes to more than 15M (more than 9.5 GB), and the OOM killer ended the engine (rc 137) twice. Ropes cannot be flushed in the middle of a search.
- Fix: in on_search, when rss is above 0.9 x hardmem, save the checkpoint (which keeps the search bounds) and execv itself. The search then resumes with fresh tables. Tested from gen 283: hi-lo narrows across restarts and events advance (12249 to 12258). Caps are now ropecap 8e6, memcap 6e9, hardmem 9e9.

## 13 Dec 15:45Z: second right-end visit at t=4.35547e694
- Event 12634 (events.txt line), t=4.355473242511681e694. Like the first visit (event 9340, t=3.27966e525), the event field jumps by ~46-48 and a restructure sweep starts: J resets 3314→165, rhochg ~9.7k, events 12633→13260 by 15:53Z with t unchanged. No halt.
- Exponent ratio between visits: 694.64/525.52 ≈ 1.322 (a guess only; one ratio).
- Sweep runs at roughly 50 events/min with the fast engine (first sweep: ~2,500 events).

## 14 Dec 08:50 UTC: direct failure search (--fastsearch); second sweep over
- The second sweep ended near event 15,905 (t moves again: 2.24e696 at 08:40Z). Late in the sweep the old search ran about 15 events/h.
- New engine engine/chain2x_fastsearch.cpp, flag --fastsearch. The right side is a chain of streaming transducers: block k maps each input symbol to a contiguous output segment. Instead of a gallop/bisect over prefix(rp, g), Side::find_fail_prefix runs the chain once. At the first block k that throws, lf() descends the rope to the first failing symbol, using memo hits for clean subtrees and at most one state cycle for POW nodes. lo_out() then maps that offset back through blocks k-1..0, using the memoised output lengths and divmod over the POW cycle. p is the block-0 offset. The engine rechecks prefix(rp, p), and iterates if a later block fails first. Any inconsistency falls back to the bisection.
- Test from the 15,631-event checkpoint: 7 min reached t=7.1e851 (16,679 events), with every search resolved in 2 runs (fs=113/0/226) and 0 fallbacks. All 15,935 events shared with the live run are byte-identical, and --check-ckpt passed.
- The test died at about 1e719 with "big number overflow" at NW=40 (2560 bits). The job is now built with NW=96 (about 1e1849). Raise it again before t approaches that.
- Live job switched at 08:53Z (job.json run + --fastsearch, build NW=96) and reached 3.2e788 by 09:00Z.

## 14 Dec 09:20 UTC: right-end visits so far (events.txt field 2 jumps by 44-48)
- event 5079 at 1.87e295, 6856 at 4.20e377, 9340 at 3.28e525, 12634 at 4.36e694, 17131 at 1.23e946. Exponent ratios: 1.28, 1.39, 1.32, 1.36. Each visit grows the right end by one block and starts a restructure sweep. With --fastsearch the 17131 sweep finished in minutes. No halt at any visit.

## 14 Dec 10:15 UTC: fifth visit's sweep stalled on one event; fixed with --evcap 3e7
- The fifth right-end visit (event 17131, t=1.23e946) starts a sweep like the earlier ones (events at the same t, events.txt field 2 +2 per event). It is NOT over: at event 17490 (~360 events in) the engine stopped advancing.
- Diagnosis (instrumented copy engine/chain2x_fastsearch_gcdiag.cpp; logs gcdiag_*.log): the event's left oracle descends ~470 frames from level j=2270. Completed oracles per level near the top follow Fibonacci ratios (1,2,3,6,10,17,28,46,...), so the top ~40 levels miss the memo every time; the highest completed level rises by one per ~66M oracles (~4.5 min at gcmem 9e9). That is ~400 levels, ~30 h in one step_engine call, which cannot be checkpointed (saves happen only between events), and node cleanups (gc) with a smaller budget recompute dropped work (done counts double at gcmem 2.5e9). rver stayed constant (1 version), so stale core-rho keys are not the cause.
- The old --evcap 1e9 would only abandon such an event after ~70 min; earlier chunks were stopped before that by restarts.
- Fix: --evcap 3e7 (main-phase events need ~1e4 oracles, so the cap never fires there). The engine abandons the event, simulates plainly and re-picks the cut (b alternates -34940/-32392/-31270). Test from the 17490 checkpoint: events 17490 -> 17578 in 7 min. Live job switched ~10:13Z.
- 14 Dec 12:40Z: with --evcap 3e7 most sweep time went to capped events (~5 events/min). Test with --evcap 5e6 from event 17,732: 121 events in 7.4 min (~16/min), log evcap5e6_test.log. Live job switched to 5e6. (A machine restart at ~10:38Z lost about 1.5 h; the run resumed from gen 556.)
- 14 Dec 15:25Z: the fifth sweep is over. t moves again (1.91e964 at event 21,715). The sweep ran from event 17,131 to about 21,500 (~4,400 events; the fourth was ~3,270). No halt.
- 14 Dec 17:13Z: after the sweep, the main phase also hits heavy events (fails 'event oracle cap' 114 times in 25 min at 5e6; at 1e8 two caps in 7 min and no progress). 6-minute tests from event 22,828 (t=1.10e1197), NW=256: cap 5e6 -> 23 events, t=4.9e1201; 1e6 -> 65 events, t=2.9e1210; 2e5 -> 90 events, t=5.1e1215. Logs evcap*_test.log. Live job now --evcap 2e5, build NW=256 (about 1e4932).
- 14 Dec 17:35Z: SIXTH right-end visit at event 23,015, t=6.70834e1235 (field 2 jumps by 44). No halt. Exponent ratio 1235.83/946.09 = 1.306 (earlier: 1.28, 1.39, 1.32, 1.36). With --evcap 2e5 the sixth sweep runs at ~200 events/min (24,430 events by 17:33Z).
- 14 Dec 18:46Z: sixth sweep over (events 23,015 to about 29,000, ~6,000 events). t moves again: 4.25e1263 at event 29,031. No halt. Merge-train patch item28-chain2x-fastsearch queued at 18:04Z (reach 6.70e1235).
- 14 Dec 20:05Z: SEVENTH right-end visit at event 31,116, t=1.98239e1699 (field 2 jumps by 36). No halt. Exponent ratio 1699.30/1235.83 = 1.375. Its sweep is running fast (32,683 events by 20:08Z). NW=256 is good to about 1e4932.
- 14 Dec 22:55Z: seventh sweep over (events 31,116 to about 39,400, ~8,300 events; sweeps grow: ~3,300, ~4,400, ~6,000, ~8,300). t moves again: 1.12e1765 at event 39,531. No halt.
- 15 Dec 01:10Z: EIGHTH right-end visit at event 42,026, t=2.02637e2286 (field 2 jumps by 48). No halt. Exponent ratio 2286.31/1699.30 = 1.345. Next visit near 1e3100 is within NW=256 (about 1e4932). The cloud machine restarted right after; relaunched.
- 15 Dec 07:35Z: eighth sweep over (events 42,026 to about 52,900, ~10,900 events; sweep lengths ~3,300, ~4,400, ~6,000, ~8,300, ~10,900). t moves again (2.10e2286 at event 52,928). No halt.
- 15 Dec 13:20Z: NINTH right-end visit at event 56,509, t=1.75787e3033 (field 2 jumps by 46). No halt. Exponent ratio 3033.25/2286.31 = 1.327. Build raised to NW=384 (about 1e7398) for the next chunk, since a tenth visit near 1e4000 and an eleventh near 1e5300 would pass the NW=256 limit.

## 15 Dec 2026, 14:15 UTC: cut log hit the mount's file size limit
From 12:52 UTC every publish failed with `[Errno 27] File too large`: cuts.txt passed 512 MiB (gen 832, event 56336, was the last on the mount). The run kept going locally to event 57965 (t=1.75787e3033). cuts.txt is only a log (the engine reads it back just to count cuts), so the full log was archived gzipped (555 MB -> 36 MB) at cuts_archive/cuts_0001-7352_upto_event57965.txt.gz and the checkpoint was rebuilt with only the last cut, as local generation 833, then relaunched. The cut counter in PROGRESS restarts from 1 after this point (add 7351 for the true count). The log grows about 22 MB/hour, so the same trim is needed again in about a day unless the engine is changed to write cuts.txt compressed or rotated.

## 15 Dec 2026, 14:58 UTC: cap test in the ninth sweep
From gen 838 (event 58003), 6 minutes each: both caps reach event 58037 within 3 min, then slow. Cap 5e4: 58040 (915 cap hits, ~46M oracles). Cap 2e5: 58038 (324 cap hits, ~65M oracles). Nearly every oracle is spent in capped attempts, so these events need many pivot re-choices; a smaller cap only helps a little. Switched the job to --evcap 5e4. Logs: evcap5e4_sweep9_test.log, evcap2e5_sweep9_test.log.

## 15 Dec 2026, 18:50 UTC: engine archives old cuts by itself
New flags `--cutsarchive FILE --cutsmax BYTES` (default 150e6): at a save, once cuts.txt passes cutsmax, all but its newest ~20 MB is appended gzipped to FILE (gzip members concatenate) and dropped from the checkpoint, so generations stay well under the mount's 512 MiB file limit. The job now passes `--cutsarchive cuts_archive/cuts_from_event57965.txt.gz` (from the next chunk, ~20:28 UTC). If a chunk dies before its next publish, a stretch of cuts can be archived twice; drop repeated (t, message) pairs when reading. The PROGRESS cut count only counts cuts still in the checkpoint. Unit-tested the function in isolation (pairs kept aligned, concatenated archive reads back whole); the engine itself was not run alongside the live job.

## 16 Dec 2026, 12:35 UTC: why the ninth sweep is slow, and --capskip
- Traced from gen 1045 (event 60,813) with CHAIN_EVTRACE=1 (per-attempt lines, plain vs engine wall time). Each committed event (pivot b=-113858, nearly free: 0 new oracles) is preceded by ~170 attempts at another pivot (b=-97550) that each hit the 5e4 oracle cap. Between attempts the plain simulation (dlearn + 2M-step pivot pick) does the real progress. Engine time was ~90% of wall time (4 min: 4 events; engine 177 s, plain 19 s). Log capskip_off_trace.log.
- New flag `--capskip`: when the engine caps at a pivot, the next 1, 3, 7, ... up to 255 rounds that pick the same pivot skip the engine and only run plain simulation; reset by the next committed event. Plain simulation is exact, so results are unchanged; only wasted capped attempts are skipped. Same 4-minute test: 12 events (3x). Log capskip_on_trace.log. A variant that keeps the backoff across events gave the same 12.
- The job now runs with --capskip (from the relaunch at ~12:40 UTC). Remaining per-event cost: one fastsearch excursion (~2.3 s, a "response R block k: D->A" mismatch) plus ~14 caps.

## 18 Dec 2026, 10:53 UTC: --rhofix 1 near the tenth right-end visit
- From about 09:00 UTC (event 75,653, t=1.5e4007) events slowed to a few per hour: each failed many times with "rho unknown R block 55939" (later 55980), i.e. the probe could not find the right response at the far right end, and with --rhofix 0 that aborts the attempt.
- With --rhofix > 0 a failed probe falls back to a plain_rho guess (still checked by the response checks, see 11 Dec notes). 6.6-min test from gen 1577 (event 75,667, t=1.2e4010): 51 events to t=5.5e4020, rhofix=7 fixes/107 guesses/0 cycles, no rho-unknown failures (log rhofix1_visit10_test.log). The previous 2-h chunk made ~13 events.
- Job switched to --rhofix 1 (backup of job.json: job.json.bak-pre-rhofix1). Ninth sweep ended ~event 70,980 (~14,460 events). Tenth visit predicted ~1e4000-1e4200.
- 18 Dec 12:30Z: TENTH right-end visit at event 76,077, t=3.62176e4095 (field 2 jumps by 50). No halt. Exponent ratio 4095.56/3033.25 = 1.350. Lead-in: event 76,075 took ~35 min under --rhofix 1 while ~2,100 response fixes walked a carry through the right blocks (E->C / B->C at blocks ~56,400-56,950), then the visit and a fast sweep (77,170 events by 12:31Z). NW=384 holds to ~1e7398; an eleventh visit near 1e5500 is still inside it.

## 19 Dec 2026, 12:23 UTC: tenth restructure sweep finished
t left 3.62176e4095 between events 95,614 and 95,629 (first report t=3.62661e4095 at event 95,629). Sweep length about 19,540 events (76,077 -> ~95,620), matching the ~19,500 forecast from the 5,685 / 7,911 / 10,720 / 14,460 progression (ratio ~1.35). No halt. Running at roughly 450-500 events/hour with --rhofix 1; PUBLISH FAILED 0 throughout; several container restarts on 19 Dec each resumed from the last generation. Eleventh right-end visit expected near t ~ 1e5500 (within the NW=384 range).

## 20 Dec 2026, 01:20 UTC: new linear phase from event ~99,570 (t ~ 1.0e4916)
- After the tenth sweep, Fibonacci growth (t x phi per event) ran from ~95,620 to ~99,570 (t 3.6e4095 -> 1.05e4916, ratio 4916/4095 = 1.20, below the usual ~1.35 visit ratio). Then t switched to LINEAR growth: the per-event increments repeat exactly with period 6 (9.771e4913, 6.148e4912, 9.771e4913, 9.391e4913, 9.949e4912, 9.391e4913), average 6.65e4913 per event (7.28e4913 in the first ~2,000 events). Events are fast (~270/min). Field 2 (span-1) still +2 per event; no right-end jump.
- Tape (gens 1980-1982, events 104,041-106,148): head parked at -153041 in all three dumps. Everything left of the head is a uniform (1100)^n block (n = 14,997 at event 106,148; grows by one block per 2 events). Right of the head: odd runs with single-0 separators (5,1,11,7,17,13 ...), ~131.6k ones; ~9,000 cells change between consecutive dumps, spread evenly over -153,100 .. -13,900; the far right (-13,900 .. 74) is untouched. Not a translated cycle (right part differs between dumps).
- Not seen in the 9th->10th cycle (no constant-length plateau besides the sweep in events 70,900-76,080). Linear growth cannot reach the predicted 11th visit near 1e5500, so either this phase ends (e.g. when the right side is fully rewritten) or the engine is mis-stepping. Caution: the 11-12 Dec "chaotic phase" was a hash-collision artefact; exact-period increments are what a wrong memo hit would look like. No independent check yet.
- 02:40Z: direct plain simulation (tmp sim.c, 3e9 steps) from the gen at event 118,214 (t=1.257e4918): no halt; head stays in [-153113, -152408] (pivot -153041, ~70 cells left, ~630 right); 76.7M right excursions past the pivot, all return in A (entered in B 38.3M, E 23.7M, C 14.6M). Consistent with the engine's passive-right model; 3e9 steps is negligible against the ~6.7e4913 steps per event, so this does not verify the event costs.
- 03:20Z: the linear phase ended near event 123,000 (t=1.575e4918). From there the per-event increment itself grows linearly, about +1.33e4912 per event (avg inc 8.1e4913 at 123,000 -> 1.92e4915 at 124,400; increments now repeat with period 3, e.g. 2.151/2.248/2.242e4915, each slightly larger), so t is growing quadratically in events. Left of the head is still a uniform (1100)^n block (n=24,312 at event 124,679, tape min -250289); head still parked at -153041; the right side's run statistics look unchanged. Quadratic growth also cannot reach ~1e5500, so another change is still needed for the 11th visit.
- 04:10Z: the quadratic ramp (avg inc rising 8.1e4913 -> 9.5e4915, +~1.33e4912 per event) ended near event 130,450 (t=3.80e4919, ~7,400 events). Growth is linear again from ~130,500: avg inc 7.518e4913 per event (slightly above the first linear stretch's 6.65e4913), increments repeat with period 6 (1.056e4914, 1.043e4914, 1.792e4913, 1.043e4914, 1.056e4914, 1.659e4913). So far: linear (99,570-123,000, ~23,400 events) -> quadratic (123,000-130,450) -> linear. Looks like another nested counter level; watching whether the pattern repeats with growing lengths.

## 20 Dec 06:20Z — second quadratic ramp
- Linear phase 2 (from ~130,500): average 7.577e4913/event until event 143,919; a small step to 8.192e4913/event over events 143,919–143,924 (six-event window), then flat again.
- From event 146,550 (t ~3.975e4919) a new quadratic ramp: the 6-event average increment grows by exactly 1.33e4912 per event, the same slope as the first ramp (123,000–130,450). At 146,736 it is 3.18e4914/event.
- Pattern so far: linear (99,570–123,000, ~23,400 events) → ramp (~7,450) → linear (130,450–146,550, ~16,100) → ramp (from 146,550). If the ramp again lasts ~7,450 events it ends near 154,000.

## 20 Dec 07:50Z — second ramp ended
- The second ramp ran from 146,550 to 155,054 (~8,500 events, vs ~7,450 for the first), same slope 1.33e4912/event², peak increment 1.137e4916/event (first: ~9.5e4915).
- Linear again from 155,054 at t = 8.84e4919: 9.113e4913/event, period 6 (1.2475, 1.1602, 0.3698, 1.1602, 1.2475, 0.2825 ×1e4914).
- Linear rates so far: 6.65e4913 → 7.52e4913 (→7.58/8.19 small steps) → 9.11e4913. Linear stretches: ~23,400, ~16,100 events. Ramp lengths: ~7,450, ~8,500.

## 20 Dec 08:55Z — events.txt hit the mount's 512 MiB file limit
- From 08:11Z every publish failed with "[Errno 27] File too large": events.txt (one line per event with the full t, ~3.4 KB each) passed 512 MiB at ~158,000 events. Gens stopped at 00002055 (event 157,606); the chunk was stopped at ~162,900 and that hour is lost.
- Engine patch (chain2x_fastsearch.cpp, copied to the job's src; old source kept as .bak-pre-evarchive): new --evarchive PREFIX [--evmax 300e6 --evkeep 20000]. When events.txt would pass evmax bytes, all but the newest evkeep events go to PREFIX_<first index>.txt.gz (one new file per archiving, written via .part + mv, idempotent on rerun) and are dropped from memory; state.txt gets "evbase N" so the event count stays right. Tested on a small checkpoint: archive + events.txt reproduces the unarchived events.txt byte for byte; --check-ckpt reports the full count.
- job.json now adds --evarchive /mnt/project-files/g11g12-deep/events_archive/events and moves --cutsarchive to a fresh file cuts_from_event157606.txt.gz (the old one was 370 MB and would hit the same limit). Backup: job.json.bak-pre-evarchive.
- NOTE for analysis scripts: events.txt in a gen now starts at event index evbase (see state.txt); older events are in events_archive/.

## 20 Dec 11:30Z — third quadratic ramp
- Linear stretch 3: 155,054 to ~170,000 (~15,000 events), rate 9.11e4913/event then 8.50e4913 from ~157,800 (small step down).
- Third ramp from ~170,000 (t ~8.97e4919), same slope 1.33e4912/event². Linear stretch lengths so far: ~23,400, ~16,100, ~15,000.
- Events now come from gens with evbase (138,055 at the first archive); scripts must add evbase to line indices.

## 20 Dec 13:00Z — third ramp ended
- Third ramp 170,064 → 177,698 (~7,630 events), peak increment 1.024e4916/event; t = 1.29e4920 at its end.
- Linear again at 1.0034e4914/event, period 6 (1.2400, 0.4743, 1.2400, 1.3520, 0.3623, 1.3520 ×1e4914).
- Summary of cycles (linear length / ramp length / linear rate after): 23,400 / 7,450 / 7.52e4913; 16,100 / 8,500 / 9.11e4913; 15,000 / 7,630 / 1.00e4914. Each cycle multiplies t by ~1.1–2.3; this pace never reaches the forecast eleventh right-end visit near 1e5500, so either the cycle structure changes or the forecast was wrong.
- Tape at event 179,076 vs 118,214: head still parked at -153041 (state D); the left (1100)^n block grew from 21,079 to 51,510 blocks (exactly one per 2 events); leftmost 1 moved -237,359 → -359,083. The right side (-153,040..74) keeps the same run-length statistics (runs of 1s of lengths 1,5,7,11,13,17,... separated by single 0s; counts change by a few dozen), and the rightmost 50 cells are unchanged. So each event costs ~1e4913–1e4916 steps spent in the right-side structure, and the ramps are changes in that per-event cost, not a change in the left growth.

## 20 Dec 16:50Z — fourth ramp
- Linear stretch 4: 177,698 → ~193,570 (~15,900 events) at ~1.00e4914/event.
- Fourth ramp from ~193,570 (t = 1.307e4920), same slope.
- Fourth ramp 193,576 → 199,168 (~5,590 events, shorter than the others), peak 7.54e4915/event, t = 1.52e4920 at its end; linear again at 1.096e4914/event.
- 20 Dec ~18:07Z the machine shut down mid-chunk; relaunched 18:32Z from gen at event 199,175 with no loss beyond the unsaved minutes.

## 20 Dec 23:30Z — fifth ramp
- Linear stretch 5: 199,168 → 217083 at ~1.10e4914/event; fifth ramp starts at 217083.
- Fifth ramp ended: (event, peak increment/1e4910, t/1e4919) = 220671 489008 1.6301e+01 — only ~3,600 events long.

## 21 Dec 2026, 04:50 UTC: run stopped
Stopped at the user's choice after the chunk that ended ~04:40Z. Last published generation 00002243-d0b6856d: event 227,023, t=1.63759e4920. Write-up queued as merge-train/incoming/item30-chain2x-tenth-visit.patch. To resume: relaunch the longrun job as before.
