# 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA

bbchallenge id 55074. One of the six-state holdouts whose halting from blank tape is open (group G07, family: **Collatz-like (3z/2) phases with a growing block stack**).

| state | read 0 | read 1 |
|---|---|---|
| A | 1RB | 1RA |
| B | 1LC | 0RB |
| C | 1LD | 0LB |
| D | 1RA | 0LE |
| E | --- | 1LF |
| F | 1LB | 0LA |

## What it does

After a few hundred steps the run is a sequence of **phases**. A phase starts with the tape `P 0^z` and the head just
right of it, in state B on a blank (`P 0^z B>0`), where P is a prefix of a few hundred to a few thousand cells.

- **Sweeps.** The head zig-zags left through the block of 1s at the right end, bites four 0s off the zero block and
  returns: `0^z 1^b` becomes `0^(z-4) 1^(b+6)`. Proved for all sizes in Lean (`lean/Sweep.lean`):
  `L (00)^(a+2) (11)^(b+3) A> blank` reaches `L (00)^a 1^(2b+12) A> blank` in `10b + 38` steps.
- **Phase end.** When one or three 0s are left (z is always odd), the head walks into P, rewrites its right end, and
  turns the whole block of 1s into the next zero block. The new zero block is

      z = 4k+1  ->  z' = 6k+1          z = 4k+3  ->  z' = 6k+7          (+ a rare bonus c, below)

  so z runs 11, 19, 31, 49, 73, 109, 163, 247, 373, 559, 841, 1261, ... (z' about 3z/2). The phase that starts at z
  begins near step 0.77 z^2; phases grow by a factor of about 9/4 in steps.
- **The stack.** P is a list of blocks (1s in multiples of 6, even runs of 0s), e.g. after phase 30
  `1^6 0^24 1^6 0^24 1^12 0^18 1^6 0^4 1^12 0^18 1^6 0^4 1^6 0^10 1^6 0^8 1^6 0^4 1^6`. Each phase end rewrites only
  its last few blocks, according to z mod 4: with z = 3 mod 4 the last zero block shrinks by 4 and the last block of
  1s grows by 8 (the same game one level down); with z = 1 mod 4 a new short pair such as `0^12 1^6` is split off.
  When an inner zero block runs out, the walk reaches one level deeper and the next outer zero block gets a bonus
  c: 62 (five times), 56, 98, 146, 26 and 50 in the first 900 phases, 0 in all the others. P grows by about 4.5
  cells per phase (4,056 cells after 900 phases); no phase end rewrote more than the last 7 blocks (106 cells), and
  the first 60 cells have not changed since phase 5.

The residues z mod 4 look like coin tosses (466 phases with 1, 434 with 3 in the first 900), so the stack is a
record of a Collatz-like sequence.

**Halting** needs state C on a 0 with `0 1` to its left (C0 -> 1LD, D1 -> 0LE, E0 halts). It never happens inside a
sweep, so a halt would have to come from a phase-end walk into the stack.

## Evidence

- `c/phase.c` runs one phase cell by cell; `py/check_full.py` runs the first phases with the true z and compares with
  the reduced map below (the first 25 phases agree, to step 101,946,644,740; the phase starts are the steps of the
  plain simulator: 218, 546, 1220, 2618, 5394, 10908, ...).
- `py/drive.py` iterates the phases far beyond direct simulation: each phase is run with a small stand-in zero block
  of the same residue mod 4 and the true z is carried exactly. 900 phases ran with no halt (about 10^319 steps).
  `notes/phases.txt` lists the residue, bonus and prefix length of each phase.
- **The reduction is now proved** (`lean/Phase.lean`, kernel, written by hand). For z = 4k+11 or 4k+13, the outer
  sweeps are proved for every k, and the phase end is a sequence of moves none of which depends on k: a walk on the
  finite piece of tape left of the block `1^(6k+19)` (a bounded run, checked cell by cell), after which either state
  B turns the whole block into 0s (the next phase starts) or state A crosses it and the head comes back in state F as
  in a sweep, ready for the next walk (that is how an inner zero block of the stack is eaten, and where the bonus c
  comes from). `phase_sym`: one evaluation of this on the stack decides the phase for **every** z of the residue,
  with the next stack, z' = zmap(z) + c and the exact step count.
- `lean/Orbit.lean` chains the phases from blank tape (the first starts at step 218, z = 11, stack `1^14`).
  **900 phases, no halt in the first 10^319 steps, evaluated by Lean's kernel** (about 40 s), and **5000 phases, no
  halt in the first 10^1763 steps** by compiled evaluation (`native_decide`, about 20 s). The phase starts, the
  bonuses (62 five times, 56, 98, 146, 26, 50 in the first 900 phases) and the stack length 4,056 after 900 phases
  are those of `py/drive.py`.

## Status

Open. Proved in Lean: the halting configurations and 10^7 steps without a halt (`lean/Blank.lean`, generated), the
sweep rule for all sizes (`lean/Sweep.lean`, kernel), the phase reduction for every z of a residue
(`lean/Phase.lean`, kernel), no halt in the first 10^319 steps (900 phases, kernel) and in the first 10^1763 steps
(5000 phases, native). The deeper bounded run of the region-memo accelerator (2.16·10^163946 steps) is trusted
code, not Lean.

## Next steps

- With the reduction proved, the question is exactly about the map (stack, z mod 4) -> stack of `drive`: which
  sequences of residues let a walk reach the left end of the stack, and whether a walk can halt there. That looks
  like a question about the coin-toss sequence of a Collatz-like map, and may be out of reach; a first step is to
  describe the stack as a word over a few block types and the walk as a rewriting of its right end.
- `Orbit.lean` costs O(|P|) per phase; with a walk that only touches the end of the stack (a reversed list) it would
  reach far more phases.

## First look

Growth class **fixed/sqrt** (left: fixed, exponent 0.0; right: sqrt,
exponent 0.489). After 1,000,000,000 steps: 40,047 cells visited (31 left of the
start, 28,737 right), 22,701 ones.

- right, step 970,103,100: `1^6 0^24 1^6 0^24 1^12 0^18 1^6 0^4 1^6 0^12 1^6 0^18355 1^21020 A>0`
- right, step 985,766,418: `1^6 0^24 1^6 0^24 1^12 0^18 1^6 0^4 1^6 0^12 1^6 0^17771 1^21896 A>0`

## Pages

- [`pages/holdouts/1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA/explainer.html`](../../pages/holdouts/1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA/explainer.html)
- [`pages/holdouts/1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA/proof-status.html`](../../pages/holdouts/1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA/proof-status.html)

## Check

```sh
. /etc/profile.d/lean.sh && holdouts/1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA/lean/check.sh
gcc -O2 -o phase holdouts/1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA/c/phase.c
python3 holdouts/1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA/py/drive.py 200 out.txt       # the reduced phase map
python3 holdouts/1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA/py/check_full.py out.txt 20 ./phase   # the first phases at full size
```

## Sweep transducers (23 December 2026)

The run as two sweep transducers, as for `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`: one move reads one cell ahead
with a window of at most two cells behind. From blank tape 15 (direction, state, window) triples occur, with 29
moves. **Lean, kernel** (`lean/Sweeps.lean`, `halts_iff`, generated by `tools/sweep-transducer/sweeps.py`): the
machine halts from blank tape if and only if the frame map reaches a left sweep in state E onto a 0. **Trusted**: the run-length form of the
transducers agrees with direct simulation after every move to 3 * 10^5 steps (`sweeps.py MACHINE check 300000`);
5,722,310 turns in 2.9 * 10^7 steps, so with a window of two cells this machine is not a sweeper and the table says little. This restates the halting question; it does not decide it.

