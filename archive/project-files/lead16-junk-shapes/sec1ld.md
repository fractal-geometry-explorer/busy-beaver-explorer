
<!-- L16-junk-shapes:begin -->
## The count condition at a dirty stop, proved for every length (7 December 2026)

The section above derived, without Lean, that a dirty stop is dangerous exactly when the count sent by the last
doubling block is not a power of 2. That is now a theorem, for any number of blocks.

**Proved in Lean (kernel only, `lean/JunkShapes.lean`).** Behind the round's last doubling block the cascade crosses
blocks `0 a 0` (`000`, or `010`), each passing `⌊n/2⌋` of its `n` visits on (`blk_chain`, from `Blk.z0`, `z1`,
`w0`, `w2`), and stops on the first block that gets one visit (`blk_stop`: `000 → 100`, or the dirty `010 → 110`).
`chain_stop`: with `2^j ≤ c < 2^(j+1)` visits the cascade crosses exactly `j` such blocks and stops on the next one,
and block `i` is left `100` when `c / 2^i` is odd. `zout_zero_iff`: all `j` blocks are left `000` exactly when
`c = 2^j`. With `fin_r0` and `dirty_next` (`Shift.lean`) that is the whole picture: the next round can meet `011` at a
dirty stop only if some block behind the last doubling block was left `100`, that is, only if `c` is not `2^j`.
`one_block_safe`: with one block between the doubling block and the stop (`k = j + 1 = 2`) the count is even and in
`[2, 4)`, so it is 2, and the dirty stop is safe whatever happens elsewhere.

| blocks after the doubling block (k = j + 1) | stop on block k when c is in | dirty stop dangerous for |
|---|---|---|
| 1 | never (an even c ≥ 2 passes) | |
| 2 | {2} | nothing (proved) |
| 3 | {4, 6} | c = 6 |
| k | even c in [2^(k−1), 2^k) | every c but 2^(k−1) |

All dirty stops seen so far (4 to round 1,000,000; 20 visits to `1011` to round 4,000,000) have `k = 2`, so their
safety is now proved rather than observed. The same classification, with the same proofs, holds for the two `0LB`
machines 1RB0LB_0RC0LD_1LD1RE_0LA0RF_1RB0RD_0RB--- and 1RB0LB_0RC0LF_1LD1RE_0LA0RB_0RD0RF_0LA---, whose word pass
halves the same way; there the run's margin for each k is measured over 400,000 rounds (see their READMEs): the only
tight case is k = 3, one visit above the window. What is left here is the same inequality: a dirty stop with k ≥ 3
needs the count to fall to about half of what the round before had at the same place.
<!-- L16-junk-shapes:end -->
