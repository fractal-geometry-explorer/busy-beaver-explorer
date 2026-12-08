# `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` halts iff `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` halts (Lean)

`SegPair1RB1LA.lean` proves, on DeepMind's library (google-deepmind/cryptids) with Mathlib:

```lean
theorem BusyBeaver.SegPair_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF.halts_iff_pair :
    IsHalt target_A ↔ IsHalt target_B
theorem BusyBeaver.SegPair_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF.halts_iff_next :
    IsHalt target_A ↔ ∃ k, iterWordMacro next k s0 = none
```

`target_A` is `(load_rle_machine% "1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---").toBB` and `target_B` the same for
`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---`; `AuditPair.lean` checks by `rfl` that they are DeepMind's `target`s for the
two machines. `IsHalt` is DeepMind's halting from the blank tape. Compiled on 6 December 2026 with Lean v4.35.0-rc4 and
Mathlib built from source, on cryptids `6718bbb` (PR 74's head, which contains PRs 70 to 74); `#print axioms`:
`propext`, `Classical.choice`, `Quot.sound`.

This was already known in Coq: `holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/coq/` proves `halts_iff_corner bb`
for both machines with one model map, so the two halt together there too. This file is an independent proof on
DeepMind's definitions, and it adds a halts-iff map in Lean for DeepMind's reduction, which states only closure.

## How it is made

DeepMind's segmented-reduction proofs of the two machines (cryptids PRs 71 and 72) are the same text apart from the
table (F0 = `0RB` against `1RC`) and one hypothesis name. They prove `IsSegmentedCryptid`: from a valid state
`(mode, w, z)` (`w` and `z` two binary counters) the machine reaches *some* valid state or halts. That says nothing
about which state, so it does not by itself tie the two machines together.

1. `parts/shared.lean` writes DeepMind's case analysis out as a function `next : SegState → Option SegState`: one
   clause per step lemma (`step_default_to_mode0`, `ones3_1100_step`, `step_one_rdata_true`,
   `step_one_rdata_false`, `mode1_step`, `mode2_step`, `mode0_cryptid_step`), with `none` for the overflow case
   `mode2_overflow_halts`. It mentions no machine.
2. `parts/tpl_b.lean` and `parts/tpl_c.lean` are DeepMind's step lemmas restated with explicit targets
   (`c ⊢⁺ evalCfg (n… args) ∧ ValidSeg (n… args)` instead of `∃ c', c ⊢⁺ c' ∧ Inv c'`). The proofs are DeepMind's,
   with the target equations added (a few lines per lemma). `next_sound` packages them.
3. `assemble.py` copies DeepMind's definitions and the unchanged machine lemmas from the 0RB machine's `Proof.lean`,
   then puts the machine part twice, in namespaces `A` and `B` that differ only in `target_tm`. The `execute` tactic
   proofs go through for both tables unchanged, as they do in DeepMind's two files.
4. `parts/final.lean`: a machine whose valid orbit follows `next` halts exactly when the orbit reaches `none`
   (`isHalt_iff_orbit_none`, from the F03 pair in `tools/deepmind/wordrun/f03/`), applied to both machines.

`next` returns `none` exactly in DeepMind's halting case: in mode 0, after the left counter is counted down, the right
counter becomes `0^(k+1) 1` with the 1 in its last place (`mode2_overflow_halts`).

To rebuild: put `SegPair1RB1LA.lean` at `BusyBeaver/BB6/Equivalences/SegPair1RB1LA.lean` in a cryptids checkout at
`6718bbb` and run `lake build BusyBeaver.BB6.Equivalences.SegPair1RB1LA` (Mathlib and the imports from source took 44
minutes on 4 cores here; the file itself 20 s). `lake env lean AuditPair.lean` then prints the axioms, checks the
two tables against DeepMind's, and evaluates the first 7 states of the orbit (sizes of `w` and `z`):
`(2,1) (3,2) (7,1) (8,7) (14,4) (18,3) (19,18)`.

`nextcheck.py` is a Python copy of `next` that runs either machine cell by cell from the blank tape and checks that
the machine passes through each state of the orbit in turn (`python3 nextcheck.py 100000 30000000`: the first 8
transitions, 30 million steps, for the 0RB machine; macro steps grow exponentially).

`split/` has a second, shorter proof of the same theorem that needs no successor function: DeepMind's proof rerun on
a 7-state machine that splits F0, then a three-step jump over each F0 read (see `split/README.md`).

## Deep run of `next` (7 December 2026)

`next` is now a module of the map sweep (`tools/sweep/maps/m_1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RBZZZ.py`), each bit
list stored as (length, value), and runs on the GMP map engine `tools/sweep/gmp/`. Checks: the module against a
list-level copy of these definitions (27,449 random valid states, the first 3,000 orbit states; the first 7 sizes are
the ones `AuditPair.lean` evaluates), and the engine against the module (`difftest.py`, 0 mismatches).

**The two reductions describe the same orbit.** The mode-0 states of `next` are the rounds of the Coq model
(`holdouts/1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---/coq/SOC23Model.v`, run by `c/model23.c`): L = |w| and
X = z + rem(w) + 1. That holds for rounds 0 to 59 exactly, and at rounds 10,000, 20,000 and 96,982 both engines give
the same L, the same bit length of X − 2^L and the same X mod 2^64. `next` returns `none` exactly when this X is
2^L, the Coq corner. So DeepMind's Lean reduction and our Coq reduction, made independently, ask one question.

**Result.** 452,558 rounds (2,597,121 applications of `next` from `s0`) with no `none`; at the end |w| = L = 147,997,757 and
X − 2^L has 147,997,750 bits. This extends the model orbit's 400,000 rounds (L = 132,154,476). 6 hours on one core,
longrun job `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB----segnext-deep` (driver `drive_segnext.py` in this folder keeps the engine's
checkpoint gzipped: the states are sparse, 2.2 MB of JSON compress to 35 kB).

Credit: the reduction, the invariant and all machine lemmas are Google DeepMind's (cryptids, Apache 2.0).
