# Draft busycoq PR: 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE and 1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC halt together

Branch: https://github.com/fractal-geometry-explorer/busycoq/tree/claude/project-thread-tinjly (one commit on BB6 33209bc; pushed once the push slot is free)

Files: verify/Eqv_TailWord.v (a copy is next to this file)

Not opened upstream. Base the PR on ccz181078/busycoq `BB6`.

## Title

Eqv: 1RB---\_1LC0RF\_1LD0LC\_0RE0LF\_0RD1LA\_1RB0LE and 1RB0RA\_0LC0RF\_0LB1RD\_1LE---\_1RA0LF\_1LE0RC halt together (neither decided)

## Description

```text
This adds an equivalence proof between two BB(6) holdouts:

    tm  = 1RB---_1LC0RF_1LD0LC_0RE0LF_0RD1LA_1RB0LE  (bbchallenge id 30773)
    tm' = 1RB0RA_0LC0RF_0LB1RD_1LE---_1RA0LF_1LE0RC  (bbchallenge id 114265)

in one self-contained file, verify/Eqv_TailWord.v (371 lines), in the form of
Eqv_WordPairs.v:

    TailWord.eqv : halts tm c0 <-> halts tm' c0

What it does and doesn't establish. It does not decide either machine: it
shows that they halt together or run forever together, so the two can be
counted as one holdout. Nothing about which of the two holds is proved or
claimed.

Why they are equivalent. tm' is the table of tm read in a mirror, with the
states A..F renamed D, E, A, B, C, F, but started in what is state C of tm.
From blank tape the run of tm after 2 steps and the mirrored run of tm' after
49 steps are at the same configuration (head on 1 1, state C), except that the
second has the word W8 = 10001101 once more at the far right end. From then on
the two runs are the same step for step, except when the head moves right from
the rightmost cell q visited so far. That happens only in state B on a 1; then
tm crosses the far end in 5 steps and tm' crosses it (and W8) in 49, and both
come back in state D one cell left of q with the same cells, q having moved
two cells right.

Proof. A model Cfg is a configuration of tm in which the cells right of the
head up to q are a list, with blank tape beyond. to_config false reads it as a
configuration of tm, to_config true as the mirrored configuration of tm' with
W8 placed after q. The model step f is one step of both machines, or the
far-end crossing (far0 and far1, by execute). halts_iff with an invariant P
then gives halts (machine b) c0 <-> iter_halts f cfg0 for both b, as in
Eqv_WordPairs.v.

The invariant is a finite one about the last four cells up to q. Its abstract
configurations keep those four cells, and, while the head is among them, the
state and the head position; while the head is further left, the state is
forgotten and the head may come back in any state a move right can produce
(B, D, E or F). S0 lists the 28 abstract configurations reached from the start
(26 with the head in the window, 2 with it to the left). check_S0 (one
vm_compute) verifies that S0 is closed under the abstract step and that none
of its entries moves right from q except in state B on a 1. That is exactly
what the model needs: a move right from q in any other state, where the two
runs would part, never happens.

Checking. Coq 8.20.1 (compiled with OCaml 4.14.4): after the busycoq core
up to Individual62.v (LibTactics, Eqb, HashTable, Helper, Pigeonhole, TM,
Compute, Flip, Permute, Enumerate, Individual, BB62, Individual62), the file
compiles in about 2.5 s with no warnings of its own.
Print Assumptions TailWord.eqv: Closed under the global context. Changing W8,
one transition of tm', or removing an entry of S0 makes the file fail. (It
was first checked on Coq 8.18.0, with the same results.)

The same argument was first written in Lean 4 (Lockstep.lean and
RightEnd.lean in fractal-geometry-explorer/busy-beaver-explorer, kernel axioms
only); this file is an independent Coq version, with its own invariant.

Disclosure: the proof was found and written with the help of an AI assistant
(Claude) and checked by compiling it as described above.
```

## Notes for you

- Upstream lists one machine per equivalence class as a holdout. If this is merged, one of 30773 and 114265 drops out of the holdout list; neither becomes decided.
- Rechecked on Coq 8.20.1 on 16 November 2026 (Coq from nixpkgs `coq_8_20`, branch commit 7e615fb unchanged): the core up to Individual62.v builds, Eqv_TailWord.v compiles in 2.4 s, Print Assumptions says closed, and the three mutations (W8, one tm' transition, one S0 entry) each make it fail. No change to the file was needed. The 8.20 deprecation warnings seen in the build (List.app_length, skipn_length) come from busycoq's own core files, not this one.
- The commit is authored as "Claude <noreply@anthropic.com>"; amend the author if you want it under your name.
- The Lean source (RightEnd.lean) was not yet merged to main of busy-beaver-explorer when this was written (it was waiting for the push slot), so the PR text names the files rather than linking them.
- Before opening, check upstream BB6 for this pair: `grep -l "0LC0RF_0LB1RD_1LE---_1RA0LF" verify/*.v` returned nothing on 33209bc.
