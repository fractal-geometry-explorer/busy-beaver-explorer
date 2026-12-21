# The "no zero run of length 1 mod 4" invariant of 1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA (4 December 2026)

Question (from the compute-triage note, item 13 of next-30-20261204.md): the README guesses that a halt needs a zero
run of length 1 mod 4 in the counter word at a phase start, and lists none among the lengths it saw. Is that an
invariant worth proving, and is it the reason the machine has not halted?

**Answer: no, on both counts.** The invariant is false in the real run (phase 376), it is not what a halt needs, and
the condition that does separate halting from non-halting runs is a different one (section 3).

## 1. What a halt is, exactly

The only halt is E reading 1, and E is entered only from D reading 0. D is entered only from E (inside a D/E run)
or from C reading 0 (`0RD`). C is entered only from B reading 0 (`1RC`) and runs right while it reads 1 (`0RC`,
erasing). So every D/E run starts like this: B on a 0 writes 1, C erases the next m ones, reads a 0, and D steps
onto the next cell x. If x = 1, D goes to F and nothing happens. If x = 0, D/E turn the zeros to their left into
ones. That zero run is exactly m + 2 long (x, C's 0 and the m erased cells, with B's 1 behind it), and E reads
that 1 when the run's length is odd.

**The machine halts exactly when B reads a 0 that is followed by `1^m 0 0` with m odd.** (`dent.c`, `crun.c`
check this on the direct run: every D entry in the first 10^9 steps sees a zero run of length 2 mod 4.)

## 2. The phase-start zero runs

`drive.py` reruns `py/phasemap.py` from blank tape (same engine, C sweep with counters added: `sweep_instr.c`) and
records every phase-start word. Zero-run lengths over phases 1 to 674 (`summary.json`):

| length mod 4 | runs |
|---|---|
| 3 | 100,167 |
| 2 | 8,962 |
| 0 | 2,152 |
| 1 | **1** |

The one is at **phase 376**: the word starts `1^2 0^2 1^2 0^1 1^2 0^3 1^4 0^3 1^2 0^3 ...`, with a single 0 six
cells from its left end. This was confirmed with the unmodified `phasemap.py`, from the phase-300 checkpoint
(`phase376.json` holds that phase start). Phase 377's word has none again, and the run is known to have no halt
through phase 800. So the invariant is false, and violating it does no harm.

Planting violations by hand (`mut2.py`, `lefttrack.py`, from the real phase-200 and phase-300 words): zero runs of
length 1, 5, 9 or 13 put anywhere in the word cause **no halt in the next 12 to 30 phases** (14 tries in the
left part that changes every phase, 9 near the block). They also disappear fast. The left part is rewritten every
phase, so a planted 0^5 is gone at the next phase start. Near the block, a lone 0 is absorbed (`1^29 0 1^17`
becomes `1^47`) and a 0^5 shrinks to 0^4, then 0^3, within 3 phases.

## 3. The condition that does separate halting from not halting

Each time B reads a 0, record m mod 4 (the ones C will erase) and the two cells after the 0 that ends them. Every
sweep the phase engine ran, through phase 674:

| m mod 4 | next two cells | count |
|---|---|---|
| 0 | 00 | 507,620 |
| 0 | 01 | 1,399,120,916 |
| 0 | 10 | 2,912,119,229 |
| 0 | 11 | 54,325,083 |
| 1 | 10 | 2,911,607,682 |
| 1 | 11 | 54,232,139 |
| 2 or 3 | any | **0** |

So m is always 0 or 1 mod 4. When m is 1 mod 4, the cell after the end-zero is always 1, which is safe. A halt
needs m odd with 00 after it. That takes either m = 3 mod 4, which never occurs, or m = 1 mod 4 followed by 00,
which never occurs either.

**Random counter words show the same split** (`fuzz.py`, `fuzzinstr.py`). Words of random blocks `1^b 0^3`, put
in front of a block with K from 94 to 838 and run for 6 phases, halt in 2 to 5% of trials (random bit words: 20%).
**Every one of those halts is a single C run with m = 3 mod 4 followed by 00**, the first time m is 2 or 3 mod 4
at all. The non-halting runs again show only m = 0 or 1 mod 4. The halts all come at a phase change, when the
block is nearly used up (K0 from 2 to 7), and the head works deep into the word. Phase starts of the real run end
in the block list `1^b 0^3` with b at least 3, or in the fixed event sequence (`1^2 0^3`, then `0^7`, then
`1^2 0^2`, then the event). The random words do not.

How the run keeps m in {0, 1} mod 4: inside a sweep, B steps through the `(10)^n` that A/F made of the block. Its
C runs alternate m = 1 and m = 0, each followed by `0 1`. The last C run re-forms the block, and its m (36, 40, 44,
... on the phase-800 word) is 0 mod 4 with zeros after it. That is the README's "right end is safe". Runs of 4, 5,
8, 9 ... come where the zigzag meets the counter: `[0] 1^m 0 1 0 1 ...` with the `(10)` pairs still to its right.

## What a proof should target

Replace "no zero run of length 1 mod 4" with this candidate invariant: **every run of ones that C erases has
length 0 or 1 mod 4, and after a run of length 1 mod 4 the cell past its end-zero is 1.** It holds on about 7.3e9
C runs through phase 674, and it fails in every halting random start. To prove it:

1. Inside the `(10)^n` region and at the far end it follows from the Lean trip rules already in `lean/Passes.lean`
   (`pass_d`, `pass_c`: the block keeps an even number of ones, and the count changes by 4).
2. What is left is the turning point at the counter: the first C runs of each zigzag, and the phase changes. These
   depend only on a bounded right end of the word, the last block `1^b 0^3` (b at least 3) or the event sequence,
   together with K mod 4. A proof needs those finitely many shapes plus the event rule (the last block loses one 1
   a phase; at b = 2 the block before it takes over). The event rule is still a heuristic in the README.

So this is a proof plan, not more compute. Running past phase 800 would only add more of the same statistics. The
step after this is to enumerate the right-end shapes the real run shows at the turning point and at phase changes,
and check that the set is closed.

Files in this folder: `dent.c` and `crun.c` (direct-run checks of section 1), `sweep_instr.c` and `drive.py`
(instrumented phase engine), `summary.json` (section 2 and 3 counts), `mut2.py` and `lefttrack.py` (planted
violations), `fuzz.py` and `fuzzinstr.py` (random words), `phase376.json` (the phase-376 start),
`phases_w_every100.log` (phase starts 1 to 308, the word every 100 phases).
