# Evidence that 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- halts

Status (7 Dec 2026): strong computational evidence, **not a proof**. The independent re-check (long-run job
`1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---oracle-ffwd`, every special sweep by exact simulation, no derived rules)
halts in accelerated step 4,468,398, from the same items. The one unproven step left is the trim (step 2 below).

## What the machine does

Started on a blank tape, the left part of the tape settles into K-configurations
`items (10)^a 000 (10)^b B>`. The items are TM10-style digits `d0 u v = (10)^u 00 (01)^v`, `d1 u v = (10)^u (01)^v`,
plus markers `M = 001`, `Y_n = (10)^n 1` and `I = 1`.
The digits form a stack of binary counters (busycoq's TM10, Sk1Class2_v2, differs from this machine only in A1).
Each counter's top digit has u ∈ {0,1} (a "wall"). When a carry passes a wall, this machine does not pass it straight on as
TM10 would. It leaves a marker M above the wall, costs the digit above one unit of fuel, and rebuilds everything below with
fresh fuel. The next overflow from below delivers the marker.

## The halting mechanism

The machine halts when a carry reaches an interior `I`. An interior `I` arises from `d1(1,0)·M`, i.e. when the
deferred-carry step `ins` is applied to a wall `d1(1,1)` that sits directly on another boundary (an empty counter level).
In 33,000 random configurations run with exact simulation, every halt went this way (rhalt.py). Not every such event
halts: next to the left end of the tape the `I` is absorbed (seen for the partner machine).

## The computation

1. Exact RLE macro-simulation from the blank tape to checkpoint 5000 (`counter.drive`, specials counted).
2. From there, an accelerated simulation (work/symrun2.py):
   - each special sweep is done by the derived local rules (work/absm.py). Every rule was checked against exact simulation:
     on every special sweep of both machines from the first checkpoint, and on hundreds of random configurations per rule;
   - runs of plain carries are done in closed form (`counter.fast_forward`, the same code the exact driver uses);
   - **the one unproven step:** after each sweep, everything from the first item with both u, v ≥ 2^30 downward is replaced
     by a single digit d1(H,H), and a, b are kept ≥ H (parity preserved), H = 2^700.
3. After 4,468,397 accelerated steps the rules apply `ins` to an interior wall d1(1,1):
   `… d1(590091,736995) d1(721434,967108) d1(1,1) d0(0,2816111) …`.
4. From the state just before that step, plain exact RLE simulation (no derived rules, no replacement) halts after
   3,069 sweeps (work/fatchk2.py). The saved state is halt-evidence/symrun_A_prefatal.pkl.

## Why the replacement step is believed faithful

- **Validated:** from checkpoint 5000, the accelerated run reproduces every one of the 14,545 changes of the top 21 items
  seen in 20,000 checkpoints of the unaccelerated rule run (work/symval.py). From checkpoint 1 it reproduces all 231 / 103
  top-region changes of the exact runs of both machines.
- **Threshold- and start-independent:** the same halting event, with the same context, for thresholds 2^22, 2^30, 2^35, 2^50 and
  start checkpoints 5000 and 7000.
- **Size-independent:** with H = 2^700 and H = 2^1500, the whole 4,468,397-step trajectory is identical. Every rule
  application and every value below 2^600 match at every step; the rolling hash is the same, 42a8e37ace905035
  (work/hindep.py).
- **Structural reason:** the region below the cut only affects the items above it through carries passing its top digit.
  Its own values enter the items above only as huge fuel or u values, which are never decremented to small values within
  the run (that is what the size-independence test checks).

## What a proof still needs

1. A lemma that the replacement is exact up to the huge values. Roughly: if every item from the cut down has both values ≥ 2^30
   and the region overflows only through its top digit, then the items above evolve the same for every choice of the huge values.
2. (Now checked computationally for this run, by the oracle re-run; a general proof is still wanted.) Proofs of the local rules for general parameters (Lean, in the style of busycoq's TM10 lemmas `M_spec`, `O_spec`).
3. A checkable run of the 4.47 million accelerated steps (e.g. a verified simulator, or a certificate per step), plus the
   final 3,069 exact sweeps.

## Scale

Real time to the halt is astronomically large. The tape below the cut holds counters with values like 2^444 already at
checkpoint 5000, and each accelerated step stands for a full overflow of that region. No step count is estimated yet.
