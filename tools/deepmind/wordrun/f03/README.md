# `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---` halts iff `1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` halts (Lean)

`F03Pair.lean` proves

```lean
theorem BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RCHHH.halts_iff_pair :
    IsHalt BusyBeaver.M_1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RBHHH.target ↔ IsHalt target_B
```

where `target` is `(load_rle_machine% "1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0RB---").toBB` and `target_B` the same for
`1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---` (`#print` shows the two tables; they differ only in F0). `IsHalt` is
DeepMind's halting from the blank tape (`BusyBeaver/Defs/Core.lean`). Compiled on 5 December 2026 with Lean
v4.35.0-rc4 and Mathlib built from source, on cryptids `ab67d84` (main, after PR 68); `#print axioms`: `propext`,
`Classical.choice`, `Quot.sound`.

How the file is made (`assemble.py A.lean B.lean F03Pair.lean final.lean`):

1. DeepMind's whole `IsWordRunCryptid` proof for the 0RB machine (cryptids PR 61), unchanged.
2. From the 1RC machine's proof, only the 23 declarations that depend on its machine (the table, the raw-step
   checkers and the soundness lemmas `word_run_step_sound`, `stepMacro_none_halts`, ...), renamed with `_B`. They
   are stated over the 0RB file's definitions (modes, tokens, `ValidState`, `evalCfg`, `stepMacro`, `s0`), which the
   two files share word for word, and they compile against them unchanged.
3. `final.lean`: a general lemma (a machine with a valid word-run orbit halts if and only if the orbit reaches
   `none`), applied to both machines with the same orbit.

To rebuild: put `F03Pair.lean` at `BusyBeaver/BB6/Equivalences/F03Pair.lean` in a cryptids checkout and run
`lake build BusyBeaver.BB6.Equivalences.F03Pair` (Mathlib from source took about 75 minutes on 4 cores here; the
file itself about 3 minutes).

The explainer pages of both machines explain this result in a section "One question for two machines", written by
`explainer_section.py` (then `python3 holdouts/build_pages.py <machine>`). It runs `js/wordrun_f03.js`, a JavaScript
port of the shared `stepMacro`; `node js/check.js` checks it against the 27 orbit checkpoints of `F03Pair.lean` and
against both machines run cell by cell from the blank tape (first 400 macro states, in order).
