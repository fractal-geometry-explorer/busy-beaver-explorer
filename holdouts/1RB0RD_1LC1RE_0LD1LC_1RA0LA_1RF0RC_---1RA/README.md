# 1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA

<!-- decision note: written by holdouts/decision_banner.py -->
> **Decided: it never halts**, by a proof made outside this repository. Text below may date from before the decision and call the machine open. The details are in [`status.json`](status.json).

bbchallenge id 25604. One of the six-state holdouts whose halting from blank tape is open. Family: **counter of 1^4 blocks (left end)**.

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 0RD |
| B | 1LC | 1RE |
| C | 0LD | 1LC |
| D | 1RA | 0LA |
| E | 1RF | 0RC |
| F | --- | 1RA |


## Decided upstream (12 December 2026): never halts

[busycoq pull request 156](https://github.com/ccz181078/busycoq/pull/156) (Dennis Koshta; merged 18 December 2026 and re-expressed as the FAR certificate `verify/SOC93.v` on the mirror table, rebuilt here at ce302d9) proves `nonhalt : ~ halts tm c0` (1,171 lines).
Compiled here on 12 December 2026 (Coq 8.20.1, BB6 b1156ea, 10 s, closed under the global context; coqchk OK, 2 s). It is a return calculus for a queue of gaps between unit runs: an inductive relation `ret` describes how a call on a word of run lengths returns, with a flag bit; a halting run would yield a reachable word whose return carries the flag (`blank_loss`), and a descent on paired unit runs shows that no reachable word does.

## What it does

At every visit of the left end in state C (on a 0, then `1^4`) the tape starts with a row of n blocks `1^4 0`. Along a
stretch n grows by 1 per visit and the gap between visits tends to double (ratios 1.08, 1.15, 1.26, 1.42, ..., 1.96);
now and then n drops by 2–4 while the word of longer blocks behind the row (1^3, 1^7, 1^11, 1^23, ...) is rebuilt.
n = 27 at step 15,886,922,696 (`tools/c/tmrun.c`, `at C L`, 2·10^10 steps).

**Halting.** F on 0 is the only halt; F is entered only from E on 0, E only from B on 1: the machine halts exactly at
`B>1 0 0`. Not seen.

**Open:** the overflow rule (the left counter is short and overflows often), and whether `B>1 0 0` can occur.

## The two counters

At every visit of the hub turn, A reading 1 at cell -125 at step 5.9·10^9, the tape reads as two binary counters back to back:

- **left counter**, lowest digit next to the hub: 5-cell digits `11011` (1) and `01011` (0), the lowest digit one cell (`1` is 1); these are the blocks `1^4 0` of the row the first look saw at the left end;
- **right counter**, lowest digit next to the hub: 4-cell digits `1111` (1) and `1110` (0), the lowest digit one cell.

Each hub event takes 1 from the left counter and adds 1 to the right counter. Its cost is linear in what changes:
20 steps per left digit changed, 22 per right digit changed, plus a constant. `tools/py/bbtools/cjump.py` learns these words and costs from the run (exact
rational fit, accepted only if it predicts every observed event, whole tape and step count) and then jumps whole
stretches of counting at once; it matched direct runs exactly at every check.

**Proved in Lean** (`lean/Counter.lean`, kernel, for every `k`, `j` and every tape beyond the cells shown, written by
`py/rules.py` from 4,000 sampled events):

- `borrow` (20k + 46 steps): `L 11011 (01011)^k 0 1 A> 1 0 0 1 0 1 1 1 R` -> `L 01011 (11011)^k 1 1 A> 1 0 0 1 1 1 1 1 R`, the left counter borrowing through `k` digits;
- `carry0` (22j + 48 steps): `L 1 1 A> 1 0 0 1 (1111)^j 1 1 1 1 0 1 1 1 R` -> `L 0 1 A> 1 0 0 (1011)^j 1 0 1 1 1 1 1 1 1 R`, the right counter carrying through `j` digits;
- `carry1` (22j + 680 steps): the same beyond a 60-cell stretch of the right counter, the right counter carrying through `j` digits;
- `plain` (48 steps): `L 1 1 A> 1 0 0 1 1 1 1 1 0 1 1 1 R` -> `L 0 1 A> 1 0 0 1 0 1 1 1 1 1 1 1 R`, the most frequent short event.

**Overflows.** When the left counter runs out the hub moves and the counters are laid out again; the accelerator
then simulates directly until it can learn the new layout. Seen so far: the hub turn moved to cells -73, -100 and -125 at steps 4.8·10^6, 2.8·10^8 and 5.0·10^9. The left counter is short, so its overflows are frequent: they are the drops of n that the first look saw.

**Accelerated halt hunt.** A 30-minute run of `cjump.py` reached step 11,563,284,563 (1.16·10^10) with 282 cells visited and no halt. The left counter stays short (a few digits), so jumps are short and most events are simulated directly. That was the hub choice: the hub at -100 has a 21-digit left counter, and the hub at -73 (used then) sees only the 27-cell gearbox between the two. `tools/py/bbtools/cjump_wide.py` (separators and stretches up to 40 cells) learns the -100 hub and, keeping separators learned in earlier layouts, reaches 5.33·10^34 steps in 4 minutes with no halt (exact step count; equal to a direct run in tape, head, state and step count at step 1.5·10^10, after four relayouts). Right-counter overflows (the relayouts) at steps 1.0·10^8, 2.8·10^8, 5.0·10^9, 1.37·10^10, 1.64·10^11, 9.9·10^12, with the hub at -73, -100, -125, -130, -145, -155.

**The relayout is a shift** (thread "Decode the counter resets for #136 jumps", `/mnt/project-files/reset-decode-136/NOTES.md`). The left counter runs out every 2^m hub events and is refilled half a digit longer at the left end. When the right counter overflows, the hub moves left by s left-counter digits (s = 5, 1, 3, 2 so far); a perturbation test at the overflow of step 4.99·10^9 shows the left digits from s up pass through unchanged and only the low s digits are rebuilt into the new right side. Within an epoch every refill cycle is a multiple of 2^s events, so the overflow reads the event count only modulo 2^s.

**Halting is a parity question at the right end** (thread "Find the clean reset table for #136", [`notes/defects.md`](notes/defects.md)).
Read in the 4-cell template `111x`, the right counter carries only single-cell phase defects (378 of them in the 29
logged relayouts to 5.33·10^34, no other kind), created by the hub relayouts and drifting 4 cells per overflow toward
the right end, where they are absorbed as 7-cell end pieces. A halt (`B>1 0 0`) needs the overflow wave
`A> 1 0 0 1` to reach the end with the wrong parity: as `A> 1001 1^m (0 1^6)^k 0^inf`, the distance m + 7k has
been odd at all 18 overflows of a direct run to 2·10^10 steps (`c/wv.c`), and changing it by one cell gives ends
that halt later. One-cell defects cannot change that parity, so the residue table of the relayout (the shift s,
which reads L mod 2^s) decides when things happen but not whether the machine can halt. The end rule for all
counts is found symbolically (`py/end_rule.py`); proving the defect crossing and that relayouts only make one-cell
defects would give a nonhalting proof.

## Status

Open.

- Lean, kernel (`lean/Sweeps.lean`, written by `holdouts/1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py/sweeps.py`): the sweep rules of the self-loops.
- Lean (`lean/Blank.lean`): `step_none_iff`, no halt in 10,000 steps by the kernel, in 10,000,000 by `native_decide`.
- Lean, kernel (`lean/Counter.lean`): the borrow and carry rules of the two counters.
- C: no halt in 2·10^10 steps.
- Accelerated (`tools/py/bbtools/cjump.py`, trusted computation): no halt in 1.16·10^10 steps; with `cjump_wide.py`, no halt in 5.33·10^34 steps.

## Next steps

Decode the overflow first: here it happens every few dozen events, so it decides the long-run behaviour more than the counting does.

## Pages

- [`pages/holdouts/1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA/explainer.html`](../../pages/holdouts/1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA/explainer.html)
- [`pages/holdouts/1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA/proof-status.html`](../../pages/holdouts/1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA/lean/check.sh
./tmrun 1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA 20000000000 at C L 1500
python3 tools/py/bbtools/cjump.py 1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA 1e3000 1800      # accelerated, 30 minutes
python3 holdouts/1RB0RD_1LC1RE_0LD1LC_1RA0LA_1RF0RC_---1RA/py/rules.py                        # writes lean/Counter.lean
```
