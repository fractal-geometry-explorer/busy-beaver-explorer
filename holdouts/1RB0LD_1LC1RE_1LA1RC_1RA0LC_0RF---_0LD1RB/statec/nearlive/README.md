# Near-end liveness by replay (23 December 2026)

Result: the replay halts at the far end, in the configuration the far-end-only run predicted, and an exact re-run (every digit kept, no stand-ins) confirms it on the whole tape. Computed, not proved here; an outside Rocq proof (busycoq pull request 160) proves the halt.

Question. statec/faralone showed that the far segment of `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB` (state-C orbit
of `1RB1RE_1LC1RB_1RA0LD_1RC0LB_0RF---_0LD1RA`) halts about 3.6e7 far units after the 14 Dec true-orbit checkpoint
(fe-exact gen 9), if the near end keeps crossing into it. Here the whole tape is replayed, near end included, to see
whether the near end does keep crossing (or halts by itself, which is also a halt).

A far unit is one decrement of the second far digit in the `far:` line of the logs (the deeper far digits lose
4, 16, 64, ... per unit).

## Programs (all in this folder)

- `nl.cpp` (v1): the tape as an explicit digit list, closed-form batches (`tstar`, `applyCalls` of fe) between
  failing calls, each failing call simulated on a window of physical tape around its handler. Exact. Cost per batch
  grows like (number of digits)^2 bits.
- `nl2.cpp` (v2): the digits behind the front are kept "lazily": a node stores the phases and counts its levels had
  at its origin and the number of calls it has received since; a call count is pushed down 4-to-1 per level with
  small carries (base-4 streaming), and an allowance is lifted up the same way. Only the front F, the far zone Z and
  small zones around middle events are explicit. Optional (`IX=1`): digits whose count is far beyond anything that
  can be asked of them keep only a lower bound of log2(count); every place that would need such a count exactly, or
  where the bound is not clearly enough, stops the program (exit 13) instead of guessing.
- `nl3.cpp` + `rz.h` + `fe4.cpp` (v3, the one the long run uses):
  - `rz.h`: integers as runs of repeated base-2^54 digits (the counts are numbers like c*4^e +- small, 2/3*4^e, ...);
    `-DSPARSE` selects it, without it the same source runs on GMP. `rztest.cpp` checks it against GMP.
  - cached lift: when no level of a node can bind, its allowance is R*4^len + (one of 3 constants), R = allowance
    below. The test is exact-safe: a level with own deadline o cannot bind when o > (R+8)*4^(levels below it).
  - no global rebuilds: F overflow/underflow touches only the first lazy node (`normalizeFront`), zones are merged
    back at a failing call that is handled below them (`dissolveZones`), lazy nodes are capped (CAP1, CAPM).
  - stand-in for a relayed call (as in v2) now follows the call through whole nodes and zones to the digit that
    serves it; needed because single calls get relayed through thousands of passing digits.
  - `rz.h` base + offset: a positive number with more than 768 runs that results from an addition is kept as a
    shared constant magnitude plus a short signed offset (offset at least 64 bits shorter). Adding or subtracting
    ordinary numbers, copying, comparing with shorter numbers and taking the bit length only touch the offset;
    every other operation works on the full value. The offset is folded into a new base when it passes 768 runs.
    This is what keeps an event cheap while the front count K grows (2.8 million bits and 48,000 runs at failing
    call 43.7 million). `RZDENSE=n` sets the threshold.
  - compact state file: counts written as run tokens `r+,<digit>*<count>,...`.
  - lower-bound rule (`convertInexact`): slack = bits(count) - 2*(index from the far end). A digit is converted when
    slack >= SLACK (56 in the job), it is deeper than FKEEP+BUF, and no digit within IXM=8 places could run out soon
    (slack < SBIND=48, short, or group 0). Measured: digits that actually ran out had slack <= 41 at the node's
    origin (1,953 middle events up to 20,000 digits) and <= 28 (1,320 events near 150,000 digits). One event of a
    digit with slack s uses the fraction 2^(s-s') of a digit with slack s'.
  - after the third far event the count K of the block in front of the first digit is a 2-million-bit number
    with about 19,000 irregular base-2^54 digits (a sum of millions of yields), and now and then it becomes the first
    digit. Three things keep an event cheap then: (1) stand-ins in the local run of a failing call: K, and every
    digit whose count is such a long irregular number (more than 64 runs), is replaced by a round number
    2^(longest other count + 160 r), r = 1, 2, ... in the order of their lengths, when each is at least 400 bits
    longer than every other count of the list and than the next shorter one of them. After the run every long count
    of the result must be within 2^40 of exactly one stand-in and every stand-in that was on the tape must be found
    exactly once; the real count then gets the same change. Otherwise, and on any stop (halt, glider, limit), the
    run is repeated with the real counts (`KSOFF=1` no stand-ins, `KSOFF=2` only for K, `KSREP=1` prints how often
    they were used and repeated). This is an assumption about the engine, not a proof: its steps change a long
    count by small amounts and test it only against short thresholds; the checks below compare it with the runs on
    the real counts;
    (2) in the batch allowance a count that is 2^48 times the allowances from below cannot
    bind, so its division is skipped, and an allowance from below that is 2^48 times a count cannot bind either;
    (3) long plus small is a copy and a change of the lowest digit.
- `lr_nl3.py`, `build3.sh`, `verify.py`: longrun wrapper (280 s segments, gzip state).

## Checks

- v1 against the exact engine fe2 (full tape digests): 16,993 events from the gen-9 seed, 4,368 from a later state.
- v2 exact against v1 (full digests): 64,255 events from `true.ck`, 15,616 from a 4,558-digit state, several
  parameter sets (small F and Z to force lazy events, pulls, extensions, stand-ins).
- v2 with lower bounds against v2 exact (digest of the front): 69,620 events.
- v3 against v2 (front digests, 69,620 events from the 4,558-digit state): sparse and GMP builds, default and tiny
  node caps (CAP1=16..256, CAPM=32..512), exact and lower-bound modes, old and new lower-bound rule, with the cached
  lift re-checked against the full lift on every call (`CHKL=1`). Also 40,000 events from a 53,000-digit state
  (sparse = GMP = small caps), and 100,000 more against the pre-v3 sparse build.
- the stand-ins and the skipped divisions, against the build without them (front digests, which include K, and
  byte-identical final states): K only: 40,000 events from failing call 29,863,284 (used 18,946 times, repeated
  with K 2,106 times) and 50,000 from 34,057,970 (23,688 and 2,631). K and digits: the same two stretches (used in
  every failing call, never repeated) and 150,000 events from 38,447,855 (150,000, 0). Before the third far event
  the stand-ins never apply (60,000 events each from failing calls 5,691,643 and 20,567,542, and the 69,620
  reference events against v2, two parameter sets): those runs check the other changes only.
- `rztest`: 200,000 random structured operands per operation against GMP, and two random walks of 400,000 mixed
  operations over a pool of numbers with thresholds 2 and 6 (585,000 value checks, 125,000 of them on base + offset
  numbers).
- base + offset in the simulator, against the build before it (front digests and byte-identical final states):
  100,000 events from failing call 43,741,421 (3.3 times faster there), 150,000 from 38,447,855, 40,000 from
  29,863,284, 50,000 from 34,057,970 with threshold 20, 60,000 from 5,691,643 with threshold 6, and the 69,620
  reference events against v2 (default threshold, and threshold 6 with the small node caps and `CHKL=1`).

## Result (23 December 2026)

**The replay halts.** Started from the 14 December true-orbit checkpoint (fe-exact gen 9) and run with the near end
simulated, not replaced, the tape goes through the same four far events the far-end-only run found, and at failing
call 117,256,850 from the seed the local run of that call ends in state E on a cell with no transition, at the far
end of the tape. The near end never halted on its own, never stopped making progress (no glider, no iteration
limit), and kept crossing until the outermost far block had run out.

| failing calls from the seed | digits | lower-bound digits | far line (phase:count, far end first) | |
|---|---|---|---|---|
| 854,656 | 24,711 | 19,256 | `18:1 6:9228636 16:66849502 6:53488512` | first checkpoint of this job |
| 4,449,916 | | | `18:1 12:8010998 16:61978957 16:34006328 16:29562681670` | after far event 1 |
| 23,768,822 | 657,144 | 303,510 | `18:1 6:1262742 6:34985928 16:29352690562` | after far event 2 |
| 29,139,829 | | | `6:3 6:29357166 16:29330175514 16:4309957876` | after far event 3; the 29.4 million block is outermost |
| 58,084,329 | 758,779 | 435,721 | `6:3 6:20216802 16:29293614058` | |
| 88,976,738 | 758,737 | 717,938 | `6:3 6:9981216 16:29252671714` | 34 middle events in between |
| 116,394,968 | 758,740 | 717,938 | `6:3 6:304194 16:29213963626 16:3845110324 16:243781832092` | last checkpoint (generation 79) |
| 117,256,850 | | | | halt |

41,336 CPU seconds in the job (11.5 hours, one core), plus about 7 minutes from the last checkpoint to the halt.

What the program did at the end. The halting local run used the real counts (the stand-in run is always repeated
with the real counts on a stop). Its tape is the front (the block count K and the 12 nearest entries) and the far
zone through the end of the tape; the 700,000 digits in between are left out, as in every relayed call, on the
ground that a call crosses a long passing digit and only decrements it (the crossing rule, `lean/CrossX.lean`).
The program is written to confirm a halt on the whole tape before it reports one, and it cannot do that with
lower-bound digits, so it stopped with exit code 13 ("the whole tape is needed but some digits are inexact")
instead of 10. `HDBG=1` prints the outcome of that local run and saves its tape:

    HDBG fail#117256850 r 1 forced 1 tailHere 1 elide 1 toEnd 1 lo 11 hi 12 wend 51 EVsize 52 useKS 0 q 4 dR 0 Lsize 379 Rsize 7

(r 1 = halt, q 4 = state E). The saved tape agrees with the halting configuration of the far-end-only run,
`../halt_final.ck`, which was produced by a different program (the 14 December engine with a synthetic near end):
same state, the same 7 items right of the head, and the same 68 items left of the head. The 69th item is the first
difference: it is the count of the digit the far-end-only run was cut in. `halt_far.txt` holds those lines of both
files.

What this rests on, and what it does not show.

- It is a computation, not a proof. Nothing here is checked by Lean beyond what was already proved (the reduction
  to DeepMind's table from state C and the crossing rule).
- The simulator was compared with the exact engine and with its own earlier versions on samples (see Checks), not
  on the whole run.
- 717,938 of the 758,740 digits were held only as lower bounds. Every use of such a digit stops the program; none
  was used. The price is that the final tape is not known in full, and that the run cannot be re-checked by an
  exact engine without redoing it with all digits (v1 or `IX=0`; not attempted, the counts have millions of bits).
- From far event 3 on (failing calls 29 to 117 million) each failing call was first run with round stand-ins for
  the long irregular counts. That shortcut is an assumption about the engine, checked after every call (each long
  count must come back within 2^40 of exactly one stand-in) and compared with runs on the real counts on these
  stretches, all byte-identical: 40,000 failing calls from 29,863,284, 50,000 from 34,057,970, 150,000 from
  38,447,855, 100,000 from 70,417,638, and the last 861,882 from 116,394,968 to the halt (halt at the same call, same tape apart from the
  iteration counter in its header).
  The other 87 million failing calls of that stretch were run with stand-ins only.
- No step count: the batches are closed forms over counts of millions of bits and the step total was not tracked.

## Exact re-run (24 December 2026)

The run was repeated from the same seed with every digit kept exactly (`IX=0`) and without stand-ins (`KSOFF=1`):
job `1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB-statec-nearlive-exact`, wrapper `lr_nl3x.py`, 48,092 seconds on one
core. It halts at the same failing call, 117,256,850, and this time the program's own confirmation runs: the last
call is repeated on the whole tape with nothing left out (758,739 digits, 4,592,486 items left of the head) and ends
in state E on a cell with no transition (exit code 10). Right of the head are the same 7 items, and the 68 items
left of the head are those of the far-end replay's `../halt_final.ck`.

Checks made along this run:

- the lower-bound run against it, at the nine saved states of the lower-bound run (failing calls 20,567,542,
  27,004,405, 28,767,477, 29,863,284, 34,057,970, 38,447,855, 43,741,421, 70,417,638 and 116,394,968): the exact
  run is replayed from its nearest checkpoint to the same batch (`MAXFAIL`, `MAXB`) and compared entry by entry
  (`CMPIX=exact.st ./nl3 lowerbound.st x 0`). Every exact entry of the lower-bound state is equal and every lower
  bound is at most the true bit length (in fact one below it), 717,938 of them at the last state. So the lower
  bounds of the first run were sound, and the stand-ins changed nothing on these states;
- the older simulator `nl2` (GMP numbers, no cached lifts, no stand-ins, no base + offset) against `nl3`, both
  exact, from the seed to failing call 1,500,000: identical whole tape (40,643 entries, 1.66 billion bits of counts);
- one far call at failing call 50,302,849 run on the whole tape, once with the usual left-out stretch and once with
  nothing left out, against the normal zone run: byte-identical states 2,000 failing calls later.

This removes two of the limits listed above (lower-bound digits; stand-ins). What remains is that both runs are the
same program family: no independently written simulator has repeated the run, and the exact engine `fe` cannot,
because the counts only fit in run-compressed form (the final tape is 1.4 GB of run tokens). The final tape is not stored: it is rebuilt in 23 seconds from the last state of the job
(`gen/00000081-*/state.st.gz`, 32 MB; `IX=0 KSOFF=1 ... ./nl3 state.st out.st 600` writes `nl_final.ck`).

Independently of all this, busycoq pull request 160 (Alex Gu, 23 December 2026) proves in Rocq that the machine
halts; see the machine's README. A Lean certificate of this replay was therefore not pursued. For the record, it
would need: DeepMind's batch rule iterated n times with its allowance; the relay of a call through a passing digit
(`lean/CrossX.lean` word by word); each failing call as a checked run on a window with symbolic long counts (which
makes the stand-ins a theorem instead of a shortcut); and the lazy-digit bookkeeping (a digit behind the front as a
function of its value at the node's origin and the calls received since), which is the largest piece.

To repeat the last step (about 7 minutes; generation 79 of the job, 6.9 MB, is in the project files under
`jobs/1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB-statec-nearlive-v2/gen/00000079/state.st.gz`):

    bash build3.sh && gunzip -c state.st.gz > g79.st
    HDBG=1 IX=1 FKEEP=12 FMAX=24 FMIN=4 BUF=128 SLACK=56 ./nl3 g79.st out.st 6000   # exit 13, nl_partial_0.ck

## How to run

    bash build3.sh                       # needs libgmp-dev
    IX=1 FKEEP=12 FMAX=24 FMIN=4 BUF=128 SLACK=56 ./nl3 in.st out.st <seconds>
    PDG=file  one digest line per failing call;  MAXFAIL=n  stop at failing call n;  CHKL=1  re-check cached lifts

Exit code 10 = halt, 11 = glider (no progress), 13 = a safety check stopped the program.
`CMPIX=b.st ./nl3 a.st x 0` compares a lower-bound state a with an exact state b; `MAXB=n` with `MAXFAIL` also finishes batch n.
