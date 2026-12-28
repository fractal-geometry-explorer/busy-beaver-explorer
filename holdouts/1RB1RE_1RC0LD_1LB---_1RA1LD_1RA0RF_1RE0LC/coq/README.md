# Coq (busycoq) proof that the machine never halts

```coq
Theorem nonhalt : ~ halts tm c0.   (* tm := TM_from_str "1RB1RE_1RC0LD_1LB---_1RA1LD_1RA0RF_1RE0LC" *)
```

On busycoq's own definitions. `Print Assumptions nonhalt` prints `Closed under the global context`. Coq 8.20.1 compiles
the file in 19 minutes (`build.log`), nearly all of it one evaluation by the kernel's VM. `coqchk` was not run.

**Credit.** That the run repeats, and with which period, was found by BGGBacioiuC
(https://github.com/BGGBacioiuC/bb6-151599-returns, 28 December 2026), who proved the induction in Lean and checked
the two long computations in C. The proof here is written separately and has the computations inside it.

## The proof

- A word is a stack of bits, one per pair of cells left of the head. `visit` computes what a word does to a head that
  enters it from the right in state D or B: the word it becomes and the state (E or B) in which the head comes back.
  `visit_spec` proves it for the machine, for any word below the part that is read (`closed = false`).
- A round without its block words gives the same round with any number of them in front (`commute`, `block_step`).
  When a round fails without a block word, `next` spends one.
- `check w N P`: run N rounds from the blank tape, keep the last w bits and no block word, run P rounds more. If these
  never read below the w bits, never miss a block word, and end in the same w bits, the P rounds can be repeated for
  ever (`check_spec`).
- `check 1000 9999000 13969659 = true`, about 2.3*10^10 calls of `visit`.

`sh build.sh /path/to/busycoq` compiles it.
