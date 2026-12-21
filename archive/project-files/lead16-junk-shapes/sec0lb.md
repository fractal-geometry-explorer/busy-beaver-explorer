
<!-- L16-junk-shapes:begin -->
## Every junk shape, for every length (7 December 2026)

This settles the shape side of the junk question: every way the junk `11` can be left is listed, and each shape is
either proved harmless for every count or harmless exactly when one count misses a window of known size.

**The shapes (from the token picture of the sections above).** A round leaves tokens `000` (A), `100` (B) and
`1010` (D). The next round cuts one block per token, starting one or two cells before the token's end (the phase
rule): a B or D token is read as a doubler when the last token other than A before it is a D, and as `0 1 0`
otherwise; an A token is read as `0 0 0` or `1 0 0`. A stop leaves two `1`s side by side only on a block `0 1 …`,
and that needs `0` as the leftover, that is, a B before it with only A's in between. Going back from such a stop to
the round's last doubler: the doubler must have read a B (after a D the leftover is never `0` again before the next
doubler), and every block between is `0 a 0` (`a` = 1 for a B token, 0 for an A token). So **every junk event is
`D`, then the round's last doubler on the first B after it, then `j` blocks `0 a 0`, then the stop**, and `j` is all
that varies. This was checked on the run: the stop it predicts from the tail of the round before and the count is the
real one in all 19,404 rounds compared (rounds 3 to 20,000) and in all 399,998 rounds of the margin run below.

**Proved in Lean (kernel only, `lean/JunkShapes.lean`).** `zchain`: a pass that enters `j` blocks `0 a 0` with count
`c`, `2^j ≤ c < 2^(j+1)`, crosses them and stops on the next `0`, leaving block `i` as `bit(c / 2^i) 0 0`; with a `1`
after that `0` this is a junk event. `zout_zero_iff`: the blocks are all left `000` exactly when `c = 2^j`. All
`000` is the safe shape (the next round meets `0 0 1 1` and passes through `1011`, `junk_offset1`); any `100` among
them is the dangerous one (the next round can meet `0 1 1`, `junk_offset2_first`). A doubler sends an even count, so:

| j | junk when the doubler sends c in | dangerous for | status |
|---|---|---|---|
| 0 | never: an even `c ≥ 2` passes the `0` (`no_block_no_stop`) | | proved |
| 1 | `{2}` | nothing: the only even count in `[2, 4)` is 2 (`one_block_safe`) | proved |
| 2 | `{4, 6}` | `c = 6` | needs a count |
| 3 | `{8, 10, 12, 14}` | `c = 10, 12, 14` | needs a count |
| j | even `c` in `[2^j, 2^(j+1))` | every one but `2^j` | needs a count |

`py/junkshapes.py MAXLEN` checks the table by brute force on the word pass for every tail of up to MAXLEN tokens.

**Why the 82 junk events were harmless.** All 82 (rounds 161,210 to 14,972,152) are `j = 1`: doubler, `000`, junk.
That shape is harmless for every count, so their safety is now a theorem, not luck. A halt needs a junk event with
`j ≥ 2`, which has never happened.

**How close the run comes, by j (computed, `c/junkpair.c` + `py/junkmargin.py`, rounds 3 to 400,000).** For each
round, j is read off the tail of the round before and c is the count the round's doubler actually sent.

| j | rounds | junk window for c | smallest c seen | margin above the window |
|---|---|---|---|---|
| 0 | 70,955 | none | 2 | |
| 1 | 35,876 | 2 to 3 | 2 (rounds 161,210 and 194,646: the two junk events, safe) | |
| 2 | 25,753 | 4 to 7 | 8 (rounds 341,090 and 375,512), then 10 | 1 visit |
| 3 | 19,038 | 8 to 15 | 22 | 7 |
| 4 | 13,924 | 16 to 31 | 52 | 21 |
| 5 | 13,638 | 32 to 63 | 120 | 57 |
| 6 | 10,694 | 64 to 127 | 248 | 121 |
| 7 | 9,186 | 128 to 255 | 504 | 249 |

(Another 158,188 rounds had no B behind the last D of the round before, which leaves `0 0` before its stop cell, so
no junk at all; the junk window agreed with the real stop in every round, `MISMATCH` 0.) From `j = 3` on the run
brings about four times the bottom of the window (`c ≈ 2^(j+2)`), as one expects: the round before crossed the B
and the j blocks with its own count `m ≈ 2^(j+1)`, and the next round brings about twice that (the gap of
`offset2_gap`: `c − 2m` lies between −6 and 10 in the first 30,000 rounds). The only tight case is `j = 2`, where `c = 8` twice (the same two rounds as `nX = 8` above) against a
window ending at 7: the "one visit" margin of the section before is this row. So the open question is now one
inequality with a known shape: **whenever the round before ends `… D A* B x y`, the next round's doubler at that B
sends at least 8 visits** (and the analogous `c ≥ 2^(j+1)` for longer tails, which the run keeps with a wide margin).
It is still a statement about counts that come from the front of the word, so it is not proved here.
<!-- L16-junk-shapes:end -->
