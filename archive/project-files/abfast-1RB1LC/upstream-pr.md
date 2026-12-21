# 1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC halts

This adds `verify/M_1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_HHH0RC/`, a proof that this BB(6) holdout halts from blank tape (`Final.v`: `halts tm c0`). It halts after 346,613,804,468,191,894,895,080,818,748,230,768,977,389 (about 3.47·10^41) steps. The step count is not part of the Coq statement.

## Idea

Write A(a, b) = `0^∞ 1^a 0 C> 1^b 0^∞`. The rules on A(a, b) come from the bbchallenge wiki. `Rules.v` proves them on the tape, together with the facts that blank tape reaches A(2, 9) and that reaching any A(a, 3) halts. Away from the diagonal, a visit either grows (a even: (2a + 4, b - a - 1); a odd: (2a + 3, b - a)) or swaps ((a - b + 1, 2b + 3)). In d = b - a, s = a + b this is a doubling map on d / s.

From A(2, 9), the orbit reaches A(139754396279488, 139754396279492) at visit 79,859,656,218,973. There a is even and b - a = 4, so the next visit is A(279508792558980, 3), which halts.

## Proof

- `Check.v` follows the orbit in `Uint63`. It takes blocks of K = 12, 24 or 36 visits: it guesses K grow/swap digits from b / s, applies them with a 12-digit table, and keeps the block only if both final coordinates are at least 16·2^K. Otherwise it goes one visit at a time.
- `J000.v` to `J399.v` check the orbit in 400 segments of 2·10^11 visits with `native_compute`. The last segment ends at the halt.
- Soundness, all without `native_compute`:
  - `Block.v` (`block_ok`): a formal run of *any* digits that ends with both coordinates at least 16·2^K is exactly K visits. So a wrong guess can only get the block refused, never accepted wrongly.
  - `Tab.v` checks the table.
  - `Blk.v` and `BlkOk.v` prove the arithmetic modulo 2^63.
  - `Ex1.v` proves the single visit.
  - `Run.v` proves the runner.
- `Final.v` chains the segments.

`Print Assumptions halts_tm` lists only the primitive integer and array axioms (`PrimInt63.*`, `Uint63.*_spec`, `PArray.*`). The segments also trust `native_compute`.

## Building

Run `build.sh` from `verify/` after `make`. It needs Coq 8.20 built with the native compiler. The proof files take a few minutes. The segments are about 250 core-hours in total (15 to 50 minutes each) and are independent, so `JOBS=n` runs them in parallel. Like the other individual proofs, the folder isn't part of `make`.

The orbit was also followed independently in C, one visit at a time with exact step counts. That run gives the step count above: see `holdouts/1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC` in busy-beaver-explorer.
