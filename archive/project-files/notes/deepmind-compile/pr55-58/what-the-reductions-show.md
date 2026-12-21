# What DeepMind's 124 stack reductions show (cryptids PRs 55-58, head 84769e6)

Source: StackReduction/README.md at pr/58 and its machine table; per-machine notes in families-by-machine.json.

## Families among our 124 machines
- Interleaved pair-stacks: 66 (two stacks, one per side of the head; separator widths (l, r) mostly (3,3), (1,2), (2,1), (3,2))
- Bounded-digit counters (MItem DFA counters, d <= 9): 16
- 2-adic halving towers: 12
- Multi-layer odometers (8 old IsStackCryptid proofs upgraded): 8
- Wiki machines: 8
- Quadratic / exponential stack-ladders: 8
- Stride-k digit stacks: 4
- Base-4 separator odometers: 2
- Modes per reduction (where stated): 1-6, most 2, 4 or 5.
- 59 of 124 are noted as E1 siblings, twins or mirrors of another machine: one argument covers a cluster.

## What a reduction is
An explicit rule T on states C(a, L, R) (a counter plus two stacks of block lengths), proved to simulate the machine from blank tape, with Halt as one case of T. It decides nothing by itself. Proofs are 1,400-5,300 lines, mostly generated case trees (Nat.ble lookup trees checked by decide +kernel); the mathematical content is the rule T plus a residue "shield" (mod-2/3/4 invariants) that rules out the halting case in most branches.

## Track record upstream
The README lists 39 more machines that had a HasStackReduction and were later resolved: 16 nonhalting (13 in NonHalt/) and 23 halting (9 in Halt/). So a stack reduction has often been the step before a decision, in both directions.

## Cross-check with our own work
1RB1RA_1RC1LB_1LD0RA_1LB0LE_1LF1LD_---0LD (studied here, pages/1RB1RA_1RC1LB_1LD0RA_1LB0LE/) is filed as a "Halving Tower (2-adic stack, encUnary, mod-4 weight shield)". That matches what we proved independently in Lean: each pass halves the last block, adds exactly four ones, and a halt needs a rare parity pattern. Our analysis goes further (return map, Collatz-hard evidence); theirs gives no verdict.
