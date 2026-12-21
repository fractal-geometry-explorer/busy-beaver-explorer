# counters-b (bounded-digit counters): results, 4 December 2026

Nothing decisive: no halt found, no non-halting proof. Two pieces of structure are new, plus one deeper run:

- for 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA, the full stack map T in closed form (five affine rule families) and an exact run to 2.139·10^51,839 steps (the earlier bound was 4.36·10^17,950);
- for the odometer pair, the base-4 countdown as a closed-form era jump.

Everything here is trusted: checked against the plain machine, nothing proved in Lean. No Lean files were changed, and every `check.sh` is untouched. No longrun jobs were registered.

Files are mirrored under `holdouts/` here; the originals are in `/home/user/bbe/holdouts/<M>/`. Scratch copies of the tools are in `work/`, and run logs in `runs/`.

## 1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA

**Rule T.** At every left-end visit (state E, head left of every 1), the tape is one of two shapes:

- `A(a) = E> 0 (10)^a 1`
- `S(a; c1..ck) = E> 0 (10)^a 1 10 0 (10)^c1 0 ... 0 (10)^ck 1`

`A(a)` is the README's `C(a-2)`. One round from one left-end visit to the next is one of these rule families:

- `A(a)`, a odd: goes to `A((3a+5)/2)`.
- `A(a)`, a even: goes to `S(a/2-1; a/2)`.
- **push**, a odd: `S(a; c1, τ)` goes to `S((a-3)/2; (a-1)/2, c1+2, τ)`.
- **pop**, a even, c1 odd: `S(a; c1, c2, τ)` goes to `S((a+c1+3)/2; (a+c1-1)/2 + c2, τ)`. When k = 1 it goes to `A((3a+3c1+7)/2)`.
- **sweep**, a and c1 even. Write O = a+c1+c3+... and E = c2+c4+.... Then k even goes to `A(3O/2+E+3)`, and k odd goes to `S(O/2+E+k+1; O/2-(k+1)/2)`.

`S(1; τ)` halts after 15 steps for any stack τ. So the machine **halts exactly when a run of pushes starts with a+3 a power of two** (a ≥ 5). Push runs halve a+3. This is the same doorway as in the sibling, where x0+3 must be a power of two.

**Engine.** `py/leacc.py` is generic: any machine, left-end state and word. For each count above 16, it cuts the count down to 16 or 17 (same parity), runs the cut-down tape and its neighbours on the plain machine (C helper `py/lesim.c`), and extends the result exactly:

- counts are extended affinely, and every new piece checks its own second difference;
- step counts are extended quadratically, in Newton form.

**Validation.** `py/validate.py` compared the engine with the plain machine:

- the first 41 rounds from blank tape (to step 9,358,407,285, at `A(70798)`) agree exactly, tape and step count;
- 2,813 random configurations of the 15 orbit shapes agree, and another 187 halt in both.

**Depth.** 314,598 rounds from blank tape in 24 minutes, no halt: **2.139·10^51,839 steps**. The count is exact: 172,207 bits, sha256 of its hex 374ef5d6a54749d4. The previous bound was 4.36·10^17,950 (rleaccel). The final state is `A(a)` with a of 86,103 bits. The whole run needed 58 affine pieces, and the longest stack had 18 counters. `py/pieces.py py/pieces_table.txt` prints them all.

**Open.**

- The parity invariant is observed but not proved. On the orbit, a push always has c1 even, and a pop always gives a' and c1' of the same parity; this seems to need a mod-4 relation on the tails.
- The five rule families still have to be proved for all k (symtm rules with τ abstract, then a Lean reduction).
- Collatz-like: no residue shield is visible.

## 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA (sibling)

The same engine (left-end E, word `01`) works on this machine:

- 1,407 random configurations agree with the plain machine, with no mismatch;
- it used 109 pieces in 80,000 rounds (10^15,176 steps, exact counts).

I stopped that run because the existing 10^6-round run (more than 10^94,000 steps, `py/orbit.py` in the repo) is deeper. Nothing in the repo was changed for this machine.

Structural link: both siblings halt through the same mechanism, a halving run with x+3 a power of two.

## 1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD and twin 1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC

**Rule.** Between events, the separators are base-4 digits: r=`0`, q=`10`, p=`001`, s=`1`. A tick adds one to D = Σ d_j 4^j. The blocks follow the digit transitions:

- r→q: x_(j+1) loses 1;
- q→p: x_j loses 1;
- s→r: x_j loses 1, x_(j+1) gains 1, and the borrow passes to the next digit.

**Era jump.** `py/odojump.py` advances N ticks in closed form: the arrivals at each digit, the new digits and blocks, and the exact step count. The step count is 72(Nn+N(N-1)) + 182N + 6Σpos + 4ΣB_j + 10·#(q→p), and Σpos is a finite sum over the digit cycles. The jump also works in the "other phase" of a tick (word `01 W`).

**Validation.**

- `py/odorun.py M 0 test 200000` matches the plain macro tick map at 5,230 states (word and exact steps) for both machines.
- `py/testjump2.py M 500 3000` checks 504 plain-phase and 54 other-phase jumps (8 to 2,000 ticks) up to 1.1·10^8 ticks: 0 bad.

**Depth.** The run reaches 10^19.6 steps in 150 s. That is faster than the plain map, but far below the region-memo / product runs (10^73,459), so no depth claim.

**Bottleneck.** The remaining cost is compound separators: blocks of size 0 or 1 between digits, such as `r v s` left by a middle block that died. The digit model stops at the first one.

**Next step.** Model each compound separator as a finite digit: its cycle of glue strings, the borrows it passes on and the changes to its neighbours. Then every era between events would be a closed form, and the H2-style level description (timers about 4^k, block deaths) could be written down.

## 1RB1RF_1LC1RD_1RA1LD_1RE0LA_---0RC_0LC1RB (third odometer)

This is the same table as the twin up to renaming, started in another state.

- Left-end rounds with the word `101110` are affine but never repeat a key, so the cycle jumps found nothing in 20,000 rounds (10^9 steps).
- The macro tick map of the twin was not adapted to this machine's tape (other start, other P1 rows).

No new depth (prior 3.82·10^27,451). Open.

## 1RB1LA_1LC0RE_---0LD_1LA0LF_1RA1RE_1LA0LB

The extrapolation engine does not apply, because a round is not affine. A right-end round contains the halving loop, whose length depends on the block values. The existing Lean-proved map G and GA is the right T.

Its doorway has the same shape as the siblings': a lone block of 3(2^m - 1) ones, i.e. x/3+1 a power of two. No new work.

## 1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA and 1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC

Neither has a single-word left-end structure that the engine can use:

- 1RB1LA_1RC1RD: the left side is chaotic, as its README says;
- 1RB1RA_1RC0RE: two words, `010111` runs on the left and a bouncer word on the right, so the cut gives long incompressible separators.

No new work.

## Changed files (repo /home/user/bbe)

- `holdouts/1RB0RF_0LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/`:
  - `README.md` (new section)
  - `status.json` (2 trusted claims; summary and verdict updated)
  - new in `py/`: `leacc.py`, `lesim.c`, `orbit.py`, `validate.py`, `pieces.py`, `pieces_table.txt`
- `holdouts/1RB1LD_1RC1RE_1LA0RA_1RC0LB_0LA1RF_---1RD/`:
  - `README.md` (new section)
  - `status.json` (1 trusted claim)
  - new in `py/`: `odojump.py`, `odorun.py`, `testjump2.py`
- `holdouts/1RB1LD_1RC1RF_1LA1RD_1RE0LB_---0RA_0LA1RC/README.md` (cross-reference paragraph)
