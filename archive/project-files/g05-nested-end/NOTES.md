# G05 nested-run ending lemma (brainstorm-50 item 12), working notes

Machines: `1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---` (M1) and `1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---` (same table, other start).
Third machine of the item, `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---`, is a different table (item model), not yet looked at.
Scratch scripts: `scratch/` (copies of /tmp/g05). M1 state names throughout.

## Frame
At a *left-pass start* the tape is `0^inf 1^r [digits] D> 0 S 0^inf` (D on the separator after the last full digit block,
as after `x_left`). Call S (the cells right of the head cell) the **stream**.
Write streams in tokens: `D_n = 0 0 (1 0)^n`, `H_n = 0 (1 0)^n`, `A_n = (1 0)^n`, `o = 1` (a 1 not followed by 0).

- outer phase P: S = `D0 o` (= `0 0 1`).
- inner phase X(i): S = `D_(i+1) R`; Y(i): S = `D1 o A_(i+1) R`. U: `D1 o`, V: `A1 o` (end of a run).
- odd digit 2k+1 left-pass word: `D_(3k+2)` ("word").

## Facts (checked by simulation, not proved)
1. **Every sweep that is not a nest start changes S by a map E(S) that does not depend on the digits or r**
   (core sweeps and all left-end events raw_zero, raw_even, carry3, carry9 alike). Checked on 11,344 sweeps, 0 mismatches
   (`scratch/val1.py`). E also appends digits at the right end of the digit list (depends only on S).
2. **A nest start (r even, all digits odd, first digit 1) prepends**: S' = `D1 o A1` . words(digits[1:]) . S (string concat).
3. E in token terms: the right pass rebuilds words `D_(3k+2)` as digits and continues; it stops at the first non-word:
   - Y: `D1 o A_k R` -> `D_k R`, appends [1]
   - stopper `D_(3q+1) D_m R` (m>=2) -> `D1 o A_(m-1) R`, appends [1, 0^(2q)]
   - merger `D_(3q+3) D_m R` -> `D_(m+1) R`, appends [1, 0^(2q+1)]
   - ends: X(3q)+`D0 o` -> U, U -> V ([1,0]), V -> P ([0,0]); P -> P appends [1]
   - junctions (stopper meets separator / frozen head) give H-tokens; table in `scratch/schemas.txt`.
4. With nests allowed **only in phase X (stopper head) or P**, a random walk of the stream model (E + nests) never halts:
   120,000 E steps, 20,285 nests (`scratch/walk4.py`). With nests also allowed in phase Y (or U, V) it halts
   (e.g. stopper `D1` meets frozen `D1 o A1` -> `D1 o o A1` -> `D0 o A1` ...; `scratch/walk3.py`).
5. In real runs (no digit replacement) digits are all odd only at P and at X with r odd (`scratch/oddcheck.py`);
   never at Y, U, V.

So the decision splits into (I) closure of the stream grammar under E and stopper/P nests (finite case analysis,
provable with symtm rules) and (II) a counter lemma: an inner counter never overflows in phase Y/U/V
(equivalently, a nested run never starts during phase Y). (II) is the open arithmetic part.

## Counter parity law (14 Dec, proved on paper, checked on 5,978 random lists)
Pure counter step on a digit list w (one sweep that appends [1]): N(w) = sweeps until all digits odd.
**N(w) is odd iff w, with its trailing 1s removed, ends in 0.** Write f(w) for that indicator.
Proof: one sweep w -> w' (stop digit b = last even, O = odd suffix): if b = 0 and O all 1s then f(w)=1 and w' is
L' 1^(k+1) with L' = L with its last digit +2 (f(L')=0 unless L' empty/all odd -> overflow); if O has an odd >= 3
then f(w)=0 and w' ends 0^(2k) 1 1.. so f(w')=1; if b >= 2 then f(w)=0 and w' contains 0^(b-1) 1 .. so f(w')=1 and
w' is not all odd. So f flips every sweep and an overflow comes only out of f = 1. Same for left-end sweeps
(raw_zero/raw_even = stop digit first; carry3/carry9 give leading zeros, f = 1 after).
With appended list A instead of [1]: f' = 1 - f if A is all 1s, else f' = [last non-1 digit of A is 0].
Real runs: f = 0 at every X state, f = 1 at every Y and U state (`scratch/fcheck.py`); all-odd => f = 0, so
**no overflow (and no nest start) in phase Y or U.** V can have f = 0 (reached from `D2 H0 o`).

## Exhaustive depth-1 check (`scratch/exh.py 5 1,3,5 3`)
Nest at r = 6j+6 (j = 0..2) with first digit 1 and 0..5 further digits from {1,3,5}: 1,092 nested runs, all end
back at P; all-odd states inside them only in phase X (528, of which 3 with r even = depth-2 nests); no halt.

## Still open
The stream model with nests allowed wherever f = 0 (instead of exactly when all digits are odd, r even, first digit 1)
still halts in 11 of 400 random walks (`scratch/walk5.py`): nests at word/merger heads, or a Y head reached with
f = 0 after a word rebuild ([1,1] appended). So the closure needs a finer link between digits and stream than f.

## 14 Dec, later
- Depth-2 nested runs (e.g. from `1^12 | 1 1 1 1 1 3`): the inner run does not return to the frozen stopper; the
  generic rules consume it (`D1 D4 D0 o -> D1 o A3 D0 o -> D3 D0 o -> U -> V -> P`) and the run ends at the outer P.
- Inside a nested run the inner counter starts from a few zeros (r = 3) and overflows into the leftmost block while
  the stream words are consumed two sweeps per word: the missing invariant is a bound relating the two.
- Parity law proved in Lean: holdouts/<M1>/lean/Parity.lean (next_flip, run_par, run_overflow).
- Queued: merge-train/incoming/g05-parity-law.patch (README section, Parity.lean, py/stream/, recent.d).
- Third machine 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- is an item-list odometer with no nested runs: out of scope.

## 14 Dec, race (second pass)
- Depth 1: par per head is fixed (Y,U,V 1; stoppers 0) -> all-odd only at stoppers / P.
- Depth >= 2: active D1 meets frozen F=D_(3p+1) -> D1 o A_(3p) -> merger D_(3p) with par 0. Hand-built
  `1^12 | 1 1 1 1 1` + `D4 D0 o` nests at merger `D3 D0 o` (r=18). Real runs: 2,000 x 1e8 steps, ~1,800 all-odd, all stoppers.
- All-1 race (inner.py): from 2j+1 zeros, carry at 2^(j+1)-1, all-odd at 3*2^(j+1)-1, r=6j+12, 9*2^j-2 digits all 1
  -> self-similar, nests forever, never reaches a frozen head.
- Queued merge-train/incoming/g05-race-depth2.patch (on a2ae6b0e). g05-parity-law landed in #914.
