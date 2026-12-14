# Searching for integer-carry invariants mechanically (14 December 2026)

Brainstorm item 28 of 14 December. busycoq #152 to #155 closed with a fixed prefix, a fixed suffix and one linear
inequality read by a small integer automaton (see [`upstream-prs-150-155-dec12.md`](upstream-prs-150-155-dec12.md)).
This note builds a tool that searches for that kind of invariant, checks it on #152, and screens the 59 target-`regular`
and 17 `blocked` machines of [`HALTING_ODDS.md`](../HALTING_ODDS.md). Tools are in
[`tools/carry-invariants/`](tools/carry-invariants/). **No machine is decided.** Everything below is computed, not proved.

## Result

1. **Screen of the 76 machines** (`cscreen.py`, `screen76.jsonl`; 4 s for all 76). For each machine and each visit system
   (entry state F, exit state B, side), it finds every word of up to 7 cells whose visit orbit V(c X) = c' V^k(X)
   is closed, then measures how much of the real half-tapes entered in state F (12 samples up to 2·10^7 steps) those
   letters cover. Results:
   - **19 machines** have a system with both an amplifier (ratio > 1) and a digit (ratio < 1) covering at least 90% of
     half-tapes of at least 100 cells. These are the only ones where a #152-style carry can occur.
   - **25 machines** are covered by closed letters, but every ratio is 1 or 0 (translators), or only digits, or only
     amplifiers. Their carry is a plain odometer or a plain multiplier, so a carry invariant adds nothing to what their
     own counter decodings already say.
   - **32 machines** have no visit system that covers their half-tapes: the G01 nested block counters, the G05 base-5
     pair, the G08 translators, the G09 unary lists, the G13 wall riders and others.
2. **Carry maps from the table alone** (`carrymap.py`). For a visit system, each closed letter gets its orbit and the
   number of visits it passes on, as an eventually periodic function of the visits it receives. On #152's machine
   (system B, C, right side) this gives exactly the PR's letters with no input: `1100` (ratio 2, the doubler D),
   `0110` and `0010` (ratio 1/2, the digits o and i). The transducer agrees with direct simulation of the machine on
   300 random words for every system tried (0 mismatches).
3. **Invariant fitter, checked on #152** (`fit.py`, `run152.py`, `control152.py`). The template:
   `T = P ++ U ++ S` with `xrun(x0, T) >= theta` and `hsum(T) >= h`. P and S are the longest prefix and suffix shared by
   the late epoch words. xrun is an affine register x -> alpha_c x + beta_c per letter, with alpha_c the letter's
   ratio, and x0 is solved from the epochs (the smallest start value that every late epoch passes). A closure stress
   test builds about 300 words near the real ones (splices, letter changes, runs of one letter up to 128, deletions),
   keeps those that satisfy the template, and checks `legal(T)` and `Inv(Phi(T))`.
   - *Positive control:* the published #152 invariant (prefix Qw of 1,296 letters, the 384-letter suffix tau,
     x0 = 2 - bb/2^384, theta = 4, hsum >= 384) passes: 298 words tried, 0 counterexamples.
   - *Search from scratch:* on epochs 24 to 26 the fitter finds prefix length **1,296, the same as the PR's Qw**, a
     327-letter suffix, and surviving templates with beta = -2 for every letter, x0 ≈ 2.006 and theta = 2. That is the
     PR's shape (the PR uses D: 2x, o: 2x - 2, i: x/2 - 2, x0 just below 2, theta = 4). A first version with theta set
     to the epochs' minimum and x0 on a fixed grid refuted all 3,090 templates, so solving x0 from the epochs is the
     step that matters.
   - The stress test only refutes. A surviving template is a candidate that still needs a closure proof by hand or
     in Coq, as in the PR's 75-line `closure`.
4. **The candidates.** The 19 amplifier-and-digit machines:

| group | machines | carry letters | status for this method |
|---|---|---|---|
| #154/#155 pair | `1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE`, `1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA` | 2 and 1/2 | already decided by the PRs |
| clock and word map (G11) and G12 word | `1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---`, `1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---`, `1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---` | 2, 4, 8 and 1/2 | no epoch map: overflows are not a fixed feed (see the 12 December visit-carry note) |
| PR59 visit law (blocked) | `1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB---`, `1RB1LD_0RC0LF_1LD1RE_0LA0RB_0RD1RB_0LD---` | 2 and 1/2, 1/4 | word map proved in Lean; see below |
| two-word sweeper (G11), F02-type engine (G13), G11-T | 10 machines starting `1RB0LE_1LC0RE_0RA0LD_…`, `1RB---_1LC0RF_…`, `1RB0LD_0LC0RE_…` | **3/2** and 1/2 | new: see below |
| G11 sweeping bouncer | `1RB0LD_1RC0RB_1RD1RF_1LE0LD_1RB1LA_---0RE` | 2 and 1/3 | no epoch map yet |
| G12 counter fed by a work zone | `1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---` | 2 and 1/2 | no epoch map yet |

   - **A 3/2 carry in the two-word sweepers.** On all 10 machines of this group, the right side has closed 7-cell
     words such as `0010110` whose visit orbit passes on 3 visits per 2 received (orbit `0010110` -> `1010110` -> back,
     passing 1 then 2). They are a binary digit `0010`/`1010` fused with `110`, the b word of the README. This is probably
     where the README's event rule (R gains 3 every 2^(width of M) events) comes from; not checked. A 3/2 carry through a word is the Collatz-like
     regime, so an invariant of the #152 kind, which needs the carry to stay large, is unlikely to close there without
     a separate argument for the 3 per 2.
   - **PR59 trio.** Their word map is exact and in Lean, and their count is 2^e - c with a small deficit c
     (`lean/Deficit.lean`). But the danger is decided by the parity of c near the word end, and the run comes within
     one or two visits of `111` about once every 3,500 rounds (their README). A linear lower bound on the count, which
     is all this template can express, cannot exclude that, and the PR59 siblings with the same four rules do halt in
     round 161,211. Not attempted further.
   - **Probe of the real runs** (`probe.py`, `probe.jsonl`, 2·10^6 steps per system, 109 systems): wherever an
     outermost visit's half-tape parses exactly into closed letters, the transducer predicts the machine's result in
     most systems, but exact parses are rare (often 1 to 6 per run), because separators and word ends are not letters.
     So the screen's coverage numbers are the better guide, and an epoch map has to handle separators, as lazy6 does.

## What this needs next

- **Epoch maps for the candidates.** The fitter needs the word map Phi. Only #152 to #155 and the PR59 trio have one.
  For the two-word sweepers the Lean event rule already gives most of it (N base 3, M binary, R += 3); the open part is
  the overflow of R. Writing Phi for that overflow, as a carry through R's 4-cell digits, would let the fitter run.
- **A closure prover.** For surviving templates, the closure step is a relational invariant per cut, (carry,
  register on T, register on Phi(T)), as in the PR's `J`. It is linear except for the power-of-two scale, so a
  constrained-Horn-clause solver (z3 Spacer is installed in the sandbox) with the scale as a separate variable may
  find it. Not tried yet.

## Files (`tools/carry-invariants/`)

`snap.c` (snapshots of half-tapes per state and direction), `cscreen.py` and `screen76.jsonl` (the screen),
`targets76.txt` (the 76 machines), `carrymap.py` (carry transducer from the table, checked against simulation),
`fit.py` (template fit and closure stress test), `run152.py` and `fit152.out` (the search on #152), `control152.py` (the
published invariant as positive control), `probe.py` and `probe.jsonl` (transducer against the real run). Build:
`gcc -O2 -o snap snap.c -lm`; run from the folder: `python3 cscreen.py TM`, `python3 carrymap.py TM F B R|L`,
`python3 run152.py 26 3 1500`, `python3 control152.py`, `python3 probe.py TM F B R|L STEPS`.
