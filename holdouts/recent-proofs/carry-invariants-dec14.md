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

## Follow-up, same day: is the two-word sweepers' chain grammar closed under a change of era?

The coordinator asked for the epoch map of the two-word sweepers' overflow of R, then a closure prover. The epoch
map already exists in computable form. Inside an era the chain law (`lean/Layers.lean` of
`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---`) jumps to the last event. A change of era is one event that can be
run cell by cell (`wordchain.py jump`). So the closure question can be asked directly: does every era-end chain in the
grammar `Z d W1 c U1 a d ... Wm c Um` reach a full event in the grammar again, without halting? Tools are in
[`tools/carry-invariants/era/`](tools/carry-invariants/era/). Everything here is for
`1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---`. Everything is computed, and none of it is proved.

1. **The grammar alone is not an invariant** (`erasweep.py`, `sweep32k.jsonl.gz`). Take random words (1 to 3 pairs,
   widths up to 4) and a random N of 1 to 6 base-3 digits, jump to the era's last event by the chain law, and run the
   change of era. Of 32,000 such chains, 29,116 return to the grammar at once, 2,457 after a few full events outside
   it, and 378 stay outside it for 200 events (all of them one-pair chains with an empty W1). **49 halt.** One
   checked with a plain simulator: from `N=16(3) Z1(1) W0(0) U0(3)` the machine halts in F after 445 steps.
2. **Every halt needs N to start, from its lowest base-3 digit, with `0^a 1 2^b 1` and b ≥ 1.** That is exactly the
   block a change of era with d > 0 eats (rule R2 of the README: d = a + b + 2), with the digit after the zeros
   equal to 1 and the closing digit equal to 1. No other N pattern halted in 32,000 runs. Among targeted samples
   with this N (`target.py`, `targeted6k.jsonl.gz`: 6,000 chains), 199 halt. All of them are changes in which the wave
   comes back to the event cell in state A (the d > 0 kind of rule R3), but so are 4,373 that do not halt. So R3's
   state does not decide it. Nor do the N digits above the block.
3. **The chain decides it, and long chains protect.** Among those samples the halt rate falls with the width of Z
   (6.7%, 6.6%, 3.5%, 0.7% for widths 1 to 4) and with the number of pairs (6.9%, 3.2%, 1.9% for 1 to 3 pairs).
   It is higher when W1 or U1 is empty.
4. **The real run is protected** (`perturb.py`). The real run meets the dangerous N block at 23 of its 295 era ends
   in 300 eras (`wordchain.py jump 300`) and never halts. In the 75 real era ends 5 to 79, forcing N's lowest digits
   to each block `0^a 1 2^b 1` with a = 0..2 and b = 1..3 gives 654 changes of era. Every one returns to the grammar, and
   none halts.

**What this means for a proof.** An invariant for this machine cannot be the chain grammar plus N, because the grammar
has halting members. It has to tie N's lowest digits to the left part of the chain (Z, W1, U1 and their widths), or
show that the real chains never take the short shapes in which the dangerous block can halt. The next step is to
decode the d > 0 change of era on the halting samples (`trace.py` prints the last steps), which gives the exact chain
condition. Once that is known, a constrained-Horn-clause search is worth trying. It was not started here, because
without that condition there is nothing to give it.

Files (`tools/carry-invariants/era/`): `erasweep.py` (random era-end chains, change of era run cell by cell),
`target.py` (chains with the dangerous N, with phases and wave states), `perturb.py` (real era ends with N
changed), `trace.py`, `arrive.py`, `feat.py`, `npat.py`, and the data `sweep32k.jsonl.gz`, `targeted6k.jsonl.gz`.
Run from that folder; they import `wordchain.py` and `erachange.py` from the 0LB machine's `py/`.

## Second follow-up: what a halting change of era needs (14 December 2026)

The question left open above was what in the chain decides whether a change of era with the dangerous N block
halts. Tools: `ret2.py`, `nearkey.py`, `keysearch.py` and `turns.py` in [`tools/carry-invariants/era/`](tools/carry-invariants/era/),
data `returns6k.json.gz`. Everything is for `1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---`, on the 6,000 targeted samples
(199 halts). It is computed, not proved.

1. **No short description of the left end decides it.** The outcome is not a function of any three of: a, b, the
   widths and values of Z, W1, U1, W2, U2, their phases, or the wave's states (`keysearch.py`). It is not a
   function of (a, b) and the first 32 cells right of the event cell when the wave first returns (`nearkey.py`: 36
   conflicting samples at 32 cells, 0 only at 48). It is a function of (a, b, the whole chain), which says nothing new.
2. **Every halt comes in a second change of era soon after the first.** `ret2.py` records each return of the head
   to the event cell, and whether the head had gone past the chain's end since the last one (a carry leaving the
   chain, that is, a change of era). In all 199 halts the first change is of the kind d > 0 (the wave comes back in
   A), and **a second change follows within fewer than 3^d events** (d = a + b + 2, the number of N digits the first
   change eats). It comes back in C in 174 cases, E in 10, B in 2 and A in 2; 11 more were checked separately, with
   gaps of up to 58 events. That is a necessary condition, not a sufficient one: 1,331 samples have a second change
   that soon and do not halt.
3. **The real run never comes close.** In the real run's first 115 changes of era (`wordchain.py jump`), no second
   change follows within the first 7 returns to the event cell. Over 300 eras, after every change of kind d > 0 the
   next era lasts at least 3^d events, except once early on: era 6 lasts 35 events after a change with d = 4 (3^4 = 81).
   From era 9 on the smallest ratio of era length to 3^d is about 9·10^4. Eras grow by about 3.5 times each.

**What this gives a proof.** A candidate invariant with an integer in it: *after every change of era with d > 0, the
next era is longer than 3^d events.* Together with the grammar, it would exclude every halt seen in the
over-approximation. It is not proved to be enough, since condition 2 is only necessary. It is not proved to hold,
either. The era length is about 2^(digits of the chain) / 3^(number of words), and 3^d can be as large as N, so size
alone does not give it. It needs the fact that d is large only when N's lowest digits read 0^a 1 2^b with a + b
large. That is rare, but it is a property of N's digits, and N gains about one digit per era (350 digits after 300 eras).

**The solver step.** Not run. A constrained-Horn-clause model would need the change of era as arithmetic, the
second sweep in particular, and that is not decoded. What is there now is the pair (era length, d) as the
integer the invariant must carry. The next concrete step would be to decode the second change in the halting
samples (state C return, `turns.py` on `N=16(3) Z1(1) W0(1) U0(1)` against the non-halting `N=16(3) Z1(1) W1(1) U0(1)`, a
pair that differs in one bit of W1) and to write it as a rule on N and the new Z.
