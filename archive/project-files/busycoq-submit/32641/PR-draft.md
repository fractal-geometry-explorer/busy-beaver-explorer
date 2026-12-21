# Draft upstream PR: Prove 1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RC--- nonhalting

Fork branch: https://github.com/fractal-geometry-explorer/busycoq/tree/bb6-nonhalt-1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH
(one commit on BB6 33209bc, one new file `verify/M_1RB0RC_1LA0LD_1RB0RD_1LE0RF_0LB0RB_1RCHHH.v`, 426 lines)

## Summary
After 16,730,681,219 steps from blank tape the machine is a bouncer with a fixed far end:
`0^inf A> 0 P^k X 0^inf` with `P = 1010001000100` and a fixed 222,182-cell stretch `X`; each period
(two sweeps, two excursions of 1,517,479 and 1,511,551 steps into `X`) adds one `P`.

## Proof
- `period`: shift rules over `P` by induction, plus a computed check (`excs`) that the two excursions
  into `X` return and leave `X P`-shifted.
- reach: a memoizing 32-cell block macro simulator, proved sound against `TM.v`, runs 522,833,539 block
  crossings from blank tape; `check` reads `X` off the result. `final_ok : check final = true` by
  `native_cast_no_check` is the only computation. No tape data in the file.

## Checking
Coq 8.18.0 (native compiler unavailable, so VM fallback): about 14 min, `Print Assumptions nonhalt` =
closed under the global context. Changing N by one makes `final_ok` fail. Native timing not measured.

The same argument appears in an informal proof (gap words, period block 2443) posted on the bbchallenge
Discord in November 2026.

🤖 Generated with [Claude Code](https://claude.com/claude-code)
