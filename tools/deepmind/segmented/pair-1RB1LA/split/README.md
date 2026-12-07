# Second proof that the 1RB1LA pair halts together: split the transition

A shorter, independent Lean proof of `IsHalt A ↔ IsHalt B` for
`1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_0RB---` (A) and `1RB1LA_1LC1RD_1LA0LC_1RE0RB_1RB0RF_1RC---` (B),
on DeepMind's library (cryptids `6718bbb`, Lean v4.35.0-rc4, Mathlib from source). Compiled 7 December 2026;
`#print axioms BusyBeaver.Lead1.halts_together`: `propext`, `Classical.choice`, `Quot.sound`.
The first proof (`../SegPair1RB1LA.lean`) writes DeepMind's case analysis out as a successor function. This
one needs no successor function.

1. **Split the transition.** A♯ is A with F0 = `0RB` replaced by F0 = `0RG`, G0 = `1LC`, G1 undefined (7 states).
   While G reads 0, A♯ runs exactly as A does (G stands in for B). `make_asharp.py` copies DeepMind's proof of A
   with the new table and one change: the halting witnesses also record that the state is F. DeepMind's text
   compiles unchanged for A♯. The added theorem `halt_only_F` then shows that every halting configuration A♯
   reaches from blank tape is in state F, so A never reads F0 with a 1 to its right.
2. **Jump over F0.** If F reads 0 with a 0 to its right, A (`0RB`, `1LC`, `1LA`) and B (`1RC`, `1LA`, `1LA`)
   reach the same configuration three steps later. Elsewhere they share the table. `HaltsTogether.lean` defines a
   macro step on A's reachable configurations: a three-step jump at F0, otherwise one step (or `none` when that
   step lands on a halt). It is sound for both machines, and `isHalt_iff_orbit_none` (copied from the F03 pair)
   gives `halts_together : IsHalt MA ↔ IsHalt MB`, where `MA` and `MB` are DeepMind's `target_tm`s.

The method needs only a proof for one machine of the pair and a local re-sync. It does not need the two proofs to
be the same text.

## Reproduce

```
cd <cryptids at 6718bbb> && mkdir -p BusyBeaver/Lead1
python3 make_asharp.py . > BusyBeaver/Lead1/ASharp.lean
cp HaltsTogether.lean BusyBeaver/Lead1/
lake build BusyBeaver.Lead1.HaltsTogether      # builds the needed part of Mathlib from source first (30 to 60 min on 4 cores)
```

## Tried on the nested-block-counter twins (not a proof)

`holdouts/EQUIVALENCES.md` proves eight twin pairs halt together *unless the run meets a bad configuration*
(`TM.halt_together`). Each pair has a DeepMind proof for at least one machine. `swap_table.py` reruns that proof
text with the twin's table. For five pairs it fails only at a few macro lemmas, the cases where the twins
really part:

| DeepMind proof for | twin | lemmas that fail for the twin |
|---|---|---|
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_1RE---` | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_1LD---` | `step_mD_1_1_nil`, `step_mD_1_1_cons`, halting witness |
| `1RB0LC_0RC0RF_1RD0RE_1LE0RA_0LA0LE_0RC---` | `1RB0LC_0RC1RF_1RD0RE_1LE0RA_0LA0LE_0LA---` | 7 `step_mD_1_*` lemmas, halting witness |
| `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA0RF_0RA---` | `1RB0RC_1LC0RD_0LD0LC_1RE0LA_0RA1RF_0LD---` | 7 `step_mD_1_*` lemmas, halting witness |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LB---` | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RE---` | `step_mD_1_nil`, `step_mD_1_succ2`, `step_mD_1_1_nil`, `step_mD_1_1_cons` |
| `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0LE---` | `1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_1LA---` | 7 `step_mD_1_*` lemmas |

The halting witnesses only need a new final configuration (the twin writes a different bit before F). For the
first pair, the two failing cases are DeepMind states `(mD, L, 1 :: 1 :: R)`, and they never occur in the first
300,000 macro steps of the orbit from `s₀` (the twin's run is then the same orbit). So an orbit invariant on the
right token stack that excludes `mD` with `1, 1` on top would make that pair unconditional. That is a token-level
invariant of the kind lead 2 of `holdouts/DEEPMIND_NEW_REDUCTIONS.md` asks for. Not yet found: adjacent `1, 1`
does occur on the right stack in mode `mAR` (3 times in 200,000 steps), so "no adjacent 1, 1" is not it.
