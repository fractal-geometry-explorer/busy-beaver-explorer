# The two bulk transitions with six open variants (B1 and D1 families), 5 December 2026

Item 46 of the 5 December leads list. The mutation map ([`mutation-map.md`](mutation-map.md)) found only two bulk
transitions where six of the 23 changes stay open after its cheap deciders:

- B1 of `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` (B1 = 0LF; open variants 0LB, 0LD, 1LD, 1LF, 1RD, 1RF);
- D1 of `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` (D1 = 0RA; open variants 0LE, 0RD, 0RF, 1LF, 1RB, 1RD).

The question was what these variants share, and whether one parametrized argument covers a family including the
original. **Answer: no.** None of the 12 variants is a holdout. Each is either equivalent to its original or has lost
the arithmetic that makes the original hard. All of them are already decided in busycoq's BB6 branch (checked at
ea4f253). The bulk transition is exactly where the digit arithmetic of each machine lives.

## Both machines are odometers over the same three tokens

DeepMind's `HasOdometerReduction` files for both machines (cryptids, `Accelerations/OdometerReduction/`) use the same
stack tokens, nearest cell first: L0 = `0010`, L1 = `1010`, L2 = `110`, closed by a 1 and blank tape. The head reads a
stream in R mode, pushing tokens or turning back on a 0, and decrements the stack in L mode. The two machines differ
in what an L2 token does:

| | the stack's capacity through L2 | the stream block after a drain | stack side |
|---|---|---|---|
| `1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---` | `cap l / 2` | `000` or `100` by the parity of the capacity | left |
| `1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB` | `cap l / 3` | `010`, `110` or `100` by the capacity mod 3 | right |

So the first machine is a binary odometer with halving digits and the second a mixed base-2/base-3 one. The repository
already had the first one's visit law (`lean/Visit.lean`), which is the same system in other words: `100`/`000` is the
binary digit.

## B1 family: the variants freeze the digit

`py/b1variants.py` writes `lean/B1Variants.lean` in the first machine's folder: the table and the visit law of each of the
six variants (prefixes up to 6 cells), all checked by Lean (109 theorems). In every variant all rules that do not use B1
are the original's. The two rules that use B1 are the ones that change:

| B1 | visit to `100 s` | visit to `1011…` | upstream (busycoq BB6) |
|---|---|---|---|
| 0LF (the machine) | `000 s'`, one nested visit: a binary digit | `0001 s` | open |
| 0LD | the same | the same | equivalent to the machine: `Eqv_Misc.v` TM61 (proved through the same visit law) |
| 0LB, 1LD, 1LF | `100 s'`, one nested visit: the digit never changes | `101100`/`101110` become `100100` | never halt: `SBCv2_6x2_solved.v` (tm105, tm179, tm95) |
| 1RF | as 0LB | `10111` halts, `101100` becomes `100100` | never halts: `SBCv2_6x2_solved.v` tm152 |
| 1RD | as 0LB | `101100`, `101110` become `100100` | `Eqv_v2.v` TM1275 (mirrored) |

With `100` frozen, every block passes on every visit. Only the doublers `1010` change the count, so the right-hand word
stops counting. The run becomes a binary counter on the left and a growing stretch of `(001)^n` on the right: a sync
bouncer counter, which is what busycoq's SBC certificates prove. That is why these variants write about 15,000 to 18,000
ones in 10^9 steps, against 74 for the original.

## D1 family: the variants lose one value of the base-3 digit

`py/d1variants.py` (in the second machine's folder) computes the odometer rules of the original and of the six variants
by running the table on a finite part of the tape, and writes `lean/D1Variants.lean`: 87 rules, each proved by
evaluation for every stack and stream. D1 is used by exactly one rule of the original, `11… → 00…` (same stack, back
to R). Every other rule is the same in all seven machines.

| D1 | rules for streams starting `11` | upstream (busycoq BB6) |
|---|---|---|
| 0RA (the machine) | `11 → 00`, then `0 → 1` costs a decrement: `110` is pushed as L2 after one decrement | open |
| 0RD | the same rule (4 steps instead of 2): the whole law is the original's | equivalent to the machine: `Eqv_v3.v` TM250 |
| 0LE | `110` → push L2, `1110` → push L0, `11110` → push L1, `11111` halts (`11` read as `10`) | never halts: `LongLoopv3.v` TM11 |
| 0RF, 1RB | `110` → push L2, `1110` → back to L with `0100`, `1111` halts | never halt: `LongLoopv3.v` TM3 (0RF); 1RB ⇔ 0RF, `Eqv_v3.v` TM251 |
| 1LF, 1RD | `1100`, `1110` → push L2 with a 1 or 0 left over, `1111` halts, longer cases | 1RD: `SBCv8.v`; 1LF ⇔ 1RD, `Eqv_v3.v` TM252 |

The drained L2 digit comes back into the stream as `010`, `110` or `100` (capacity 0, 1 or 2 mod 3). In the original,
re-reading it costs 2, 1 or 0 decrements before L2 is pushed again, a true base-3 digit. In 0LE, 0RF and 1RB, `110` is
pushed at once, so it costs 1, 0 or 0. Residues 1 and 2 merge and the digit no longer carries mod 3. busycoq's
LongLoop decider then finds the run settling into a regular loop: the same sequence of macro moves, `[h2]^60`
(0LE) or `[h2]^(141·4)` (0RF), repeated with a growing count. 1LF and 1RD break the token structure more and become
bouncers (about 13,000 to 16,000 ones in 10^9 steps).

## What this means for the two holdouts

- The mutation map's 0.2% "bulk variants stay open" is a screen artefact here. Every open variant is decided upstream,
  either by an equivalence to the original or by a stronger decider (SBC, LongLoop) that the screen did not run.
- No argument parametrized over a family can cover the original. The family members are the original itself (B1 = 0LD,
  D1 = 0RD) or machines whose digit has degenerated. What makes each original hard is the digit arithmetic (halving
  with parity for B1, division by 3 with the residue for D1), and the bulk transition implements exactly that.
- New and useful: the two holdouts are the same kind of system, an odometer over L0/L1/L2, with radix 2 and 3 for the L2
  digit. If anything transfers, it is the first one's deficit analysis (`lean/Deficit.lean`: the count as 2^e − c with a
  small deficit) to the second, with 3 in place of 2. That is untested; the variants themselves offer nothing to
  transfer.

## Reproduce

```
python3 holdouts/1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---/py/b1variants.py
python3 holdouts/1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/py/d1variants.py --lean
holdouts/1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---/lean/check.sh
holdouts/1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB/lean/check.sh
```

Direct runs (`tools/c/tmrun.c`): the original and D1 = 0LE, 0RD, 0RF, 1RB run 10^10 steps without a halt (86 to 108
ones). Tape fingerprints (`tools/c/tapehash.c`, 3·10^6 steps) against all 608 holdouts: only B1 = 0LD and D1 = 0RD share
tapes with a holdout, namely their own original. The upstream file names are from busycoq's BB6 branch (ea4f253),
found by searching for each variant's table and its mirror image.
