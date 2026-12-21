# Halt hunt on stalled accelerators (16 Nov 2026)

Machines (priority order): 1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA, 1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA,
1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---, 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---.

## Twins 1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA / 1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA (shared engine geng.py)

Why the old accelerator stalled: during the return sweep of an event, a hit sequence on `eater (100)^m` emits the
20-digit rung `1 0 4 0 0 0 1 0 1 0 4 3 1 0 4 0 3 0 0 0` every 11 hits.  In that context the rung is FROZEN (every
later hit passes through it unchanged), but cycle rules could only emit `(1 0)` units, so each rung became a new
nested frame (10^14 / 10^12 nested calls).  After that was fixed, machine 2 met a second wall: G^12(2 (10030)^n X)
opens G^12(2 (10030)^(n-1) X) at its 7th visit and then works on the inner result (non-tail recursion, depth 5.7e20).

New engine rules (geng.py, 16 Nov), all derived by symbolic execution with an opaque rest:
* frozen words: h(w X) = w h(X) for every nonempty X, with a fixed crossing cost; frozen prefixes are stripped
  from runs of hits like (1 0) units; P-tokens of frozen words are crossed in one step;
* cycle rules may emit a frozen word per cycle (cost of later crossings summed in closed form);
* nested-frame rules: op^q(A[n] X) = U V^j h^(cj)(Z) from a symbolic run of one level whose inner frame answers U ++ Y.
Validation: accel_check against direct simulation (all 1,399 / 1,422 compared wall visits, words and steps), the
old event list of machine 1 reproduced digit for digit (events 1-8, visits and steps), validate_new.py: 400 random
cases + eater + nested cases, rules on vs plain recursion (words and step counts) and vs Gref: all equal.

Status (machine 2, 1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA): through event 7 (the old stall, 460 s), then the
outer wall doubles its jumps to wall visit ~10^12800 (step ~1.733e25600) with NO further event and NO halt (14 min,
STACKMB=128, ulimit -v 3 GB).  Stops because the next jump (10^12800 visits) is a carry descending through all
36,647 levels, one h^q engine frame per level (~75 KB each: big ints of ~10^4 digits), >31,000 frames -> 3 GB.
Depth ~ levels ~ 3 x digits of the visit count, so memory ~ (exponent)^2; next: make that descent iterative.
(Earlier note "died on a 10^6400 jump" was the same descent at 1 GB thread stack + heap; the 128 MB stack let it
pass 10^6400.)  README section + status.json claim written.

Status (machine 1, 1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA): reaches event 8 (visit 4.233e2237, step 3.105e4475)
in 38 s, passes the old stall in its return sweep (42,765 hooks vs 23,831), stopped by hand after ~60 min with
16,404 cell runs left of the head (from 21,646); no halt, no unknown structure; slow (discover on every handed
word, rate ~180 -> ~40 runs/min).  Next: cache failed discoveries by shape, or the event return as a transducer.

## 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---

Not extended (still 10^1757 visits): O(m) per event inherent, cost ~ decade^2 per decade, 10^3500 ~ 6 CPU-h.
py/farrun.py = accel.far loop + pickle checkpoint; matches accel.py far 200 (m=665, 4,499 events), with resume.

## 1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---

accel.py spent ~80% in re-tokenising the whole tape at every event.  py/accel2.py: chunked tape, local windows for
simulated sweeps, bulk with a heap of block-run-out times (invariant under bulks), local digit updates, and the
overflow in closed form (6 n0 + 6 sum n_i + 10 k + 15 steps; checked against rlsim at every overflow of the compared
stretch and on 300 random counters).  Identical to accel.py at every simulated sweep (tape, steps, sweeps) to 10^700.
1e2000 in ~50 s (old: ~10 min).  Long run: >= 10^4403 steps, no halt (3,656 digits, 12,849 overflows, 607 s), stopped by hand to free the core; checkpoint
in the scratchpad.  README section + status.json claim written.

## Second round (16 Nov, two cores)

Machine 2 (1RB1LF_1LC1RB_1LF1LD_1LE0RD_1LB---_1LA0LA): the 3 GB wall at 10^12800 was NOT big ints in frames
(gc census / frame-local scan: ~230 MB of ints at depth 17,800) but live cons cells growing ~ depth^2: each open
level kept its own old version of the rest of the word (a linked list is rebuilt down to the deepest change).
Fix in geng.py: DROP (below depth NDROP=1500 a level lets go of its input before handing the carry on; if the
carry stops early -> Replay, msim.try_hook redoes the call with DROP off) + SCOPE (per-frame cost counters).
Validated: accel_check 1,399 / 1,422 visits equal incl. NDROP=3/30 (replays exercised), twin's 8 events
identical with NDROP=3, validate_new 400 random ALL EQUAL with NDROP=3.  Run: 10^6400 at 324 s (was 468),
0.39 GB at depth 20k (was 1.8 GB), 10^12800 at 441 s, visit 10^25600 (step 1.733e51200) at 1,008 s: 739,128
tokens, 57,907 levels, descent 41,800 deep in 1.08 GB; no event, no halt.  Stopped there (next jump ~115k deep,
frame ints double -> ~4 GB).  README + status.json updated.

Machine 1 (1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA): sampling profile of the event-8 return shows discovery is
NOT the bottleneck (discover/rdiscover absent from the top 40); each hook hands M = 1..9 visits of the 54k-token
word to the engine and one such call costs ~200k explicit ops + ~30k rule jumps (~3 s).  try_rrule prefix scan
and frozen_prefix now computed once / cached (validated: 1,399 + 1,422 visits, 8 events identical, 400 random
equal) - little effect.  THRESH=4 was worse.  Next idea: defer the visits of consecutive hooks (the right word is
only visited between them) and apply them as one gpow, with a snapshot of the left part to roll back if the
batch hits an event.

Final (second round): machine 1 return sweep at 14,635 cell runs left (from 18,141; 43,378 hooks) after 2 h 35 min,
no halt, no new event (run stopped by its time limit).  Machine 4 (1RB1RE_1LC0RF_1LA0LD_1LE1LC_0RA0LC_1RA---)
resumed from checkpoint on the spare core: >= 10^7387 steps, 6,135 digits, 21,566 overflows, no halt.
Machine 2 final: wall visit ~10^25600, step ~1.733e51200, no event since event 7, no halt.
