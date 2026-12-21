# Does PR 158's inequality close other machines? (18 December 2026)

busycoq PR 158 closed `1RB1LE_0RC1RC_0RD0RB_1RE0RF_1LA0LE_---1RB` by replacing a finite "leaf versus block" bit with a
linear inequality: every item satisfies `M + 3·g + 2·z <= H + phi(z, H)`, so a call that finishes inside a block
always leaves a large remainder (`busycoq-pr158-dec17.md`). This note tests that idea on the two open pages that
also describe nested countdowns, and on the board entry whose missing step is closest to it. **Result: it does not
transfer to any of the three as it stands.** In each case the event that PR 158 rules out by an inequality really
happens in the run, at every scale.

## `1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---` (nested counter, board: "a closed set of round templates")

The analogue of "a leaf finishing inside a block" is a **birth**: the reservoir runs out, the last active D becomes
a new marker at the right end, and the wall marker freezes where it stands, part way through the run it was eating.
A PR 158-style invariant would say that it always stops deep inside that run. `py/levels/births.py` lists all 118
births from blank tape to 7.1·10^73 steps (4.7·10^36 rounds) with the lifted simulator `lsim3.py` (exact to
4.2·10^16 steps, trusted cycle and block jumps beyond). The result is in `data/births_census.txt`.

- 82 births stop a plain drifting marker `D t^a m t^b` in a run of Y = a + (b − 18)/5 + 8. Among the 72 with
  Y >= 1000, the remainder a/Y runs from 0.0215 to 0.9736 (for example a/Y = 0.0215 in a run of 3.5·10^20 at round
  6.2·10^22). No fixed fraction bounds it.
- In 13-blocks the remainder is 1 to 3 cells at rounds 1.2·10^2, 9.7·10^31, 4.2·10^32 and 2.8·10^34.
- 36 births stop the wall somewhere else: in one of the generator's phases (`t^10`, `1 0 t^12`,
  `1 0 t^3 1 0 t^2`, ... at every scale up to round 10^34), in the middle of a passage (`0 t^2 1 0 1 0 0 t^43` at round
  3.7·10^16, `t^13 0 t^2 1 0 t^46` at 2.3·10^18), or with two frozen markers in one run.

So the frozen wall can be any phase of any round pattern, with any remainder. A closed template set has to list
the small configurations near the generator exactly and treat the large runs generically. An inequality does not
remove those cases. What an inequality could still do is space the births apart. After a birth the new marker
gets 3z + 1 fuel from a converted run z >= 51, which is why the earlier closure attempt (`absx.py`), which forgot
that link, let births happen too close together. That is a relation between the reservoir and the runs. It is not
a "large remainder" bound.

## `1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD` (board: "Z_k with k odd and n = 12k + 9", orbit tier)

The map is proved except at Z_k with n < 12k + 12. A linear bound of PR 158's kind would be `n >= c·k + d` at every
Z-event. It cannot be inductive. In a 9/8 phase k becomes 3k/2 + 3 at the passes where n hits one residue mod 8
(M(k)), while n only grows by 9/8. A run of j such passes needs n in one class mod 8^j and multiplies k/n by about
(4/3)^j. Whether the orbit ever meets such a run is a 2-adic question about n, so a residue correction does not
help. This entry stays in the orbit tier.

## Hole-wandering trio (board: "no block shrinks to length 0")

The page says that the invariant "has to tie the stack to the blocks (sub-rounds open on long first blocks)". That
is PR 158's shape: the value a frame will see when it is popped, compared with the block it opens on. Two checks on
`1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA`:

- **Sub-round openings to 10^10 steps** (2,014): at round starts the first block can be 4. At openings inside the
  stack it is 5, 8, 9, 12, ... (4 openings at 5). So "openings are long" is false as a fixed bound. What holds is a
  relation: the first block at an opening is the first block after the landing plus one per pop of the frame above
  the mark, and the frame has about a quarter as many pops as the block that made it had cells.
- **Segment-level closure** (`py/segclosure.py`): this keeps the whole left part as its list of pair runs, marks
  and seams, and every block. Each number is exact below T and otherwise "big" with its residue mod 4. Successors
  come from the proved macro templates, run on sampled representatives. From the real stop points to 10^6 steps,
  with T = 8, it reaches **no halting configuration in 400,000 abstract states**, but it does not close. The left
  part keeps gaining short segments (`P2 1 P1 1 P2 1 ...`) and the block list grows to 8, and the real run never
  does either. Like `absbfs.py`, the abstraction is too coarse because a big pair run and the block it feeds are
  sampled independently. The earlier window abstraction reached `111` and a halt. This one keeps the segment
  structure and does not.

So what is missing is PR 158's `Stack` with continuations: each pending frame (pairs above a mark or seam) carries
an inequality between its pair count and the blocks it will meet when it returns. The next step is to write the
frame-level moves (sweep pushes, land, pop, split, open) as a small call/return machine from `lean/Rules.lean`,
then fit those per-frame inequalities over its cases, as PR 158's `Tail` was fitted.

## Files

- `holdouts/1RB1LA_1RC0LD_1LB0RE_0LA0LC_0RD1RF_0RB---/py/levels/births.py`, `data/births_census.txt`
- `holdouts/1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA/py/segclosure.py`
- `tools/py/g13/winclosure.py`, `tools/py/g13/g13stops.py`

## Addendum (18 December, later): the trio reduced to one statement about openings

`tools/py/g13/winclosure.py` is the 9 December window closure (`absbfs.py`) with two soundness fixes. Before, it
dropped cells from the window without checking them and later guessed them again from the language. Now every
cell of the new left part is checked, and the window is widened when a cell next to the unknown part changes.
With the fixes and no assumption it still reaches `111`, a halting shape. The first step that never happens in
the real run is a sub-round opening on a pair run of one pair. One assumption is then enough:

> **Opening lemma.** Whenever a sub-round opens (a stop point whose left part ends in 0), the left part ends in
> `1010`. That is, the run of pairs it opens on has at least two pairs, unless it is the whole left part.

With it the closure closes, with no halting configuration, for `1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_0RA0LA` (1,075
abstract states) and `1RB0LA_0RC0RF_0RD0RA_1LD0LE_0LA1LE_---1LB` (1,031). The lemma holds at every opening to
3·10^9 steps, and the shortest run opened on has 5 pairs (9 for the second machine). It does not help
`1RB0LA_0RC---_0RD0RF_1LD0LE_0LA1LE_1RA0RE`, whose closure grows its language without bound.

The lemma is a frame statement of PR 158's kind. The run a sub-round opens on lay below a mark or a seam until
everything above it was popped, so its length is the length it had when a sweep pushed it. To prove the lemma,
the closure has to remember that every separator in the left part is followed by at least two pairs. That is a
factor condition on 8 to 10 cells.

Tried with 8-cell factors (windows shorter than a factor must be substrings of the language). With the lemma both
machines still close (2,410 and 2,366 states). Without it, both machines fail the same way. A pop can empty the
window, and the cells guessed below it can then be any substring of the language, for example a run cut short
just above a mark. The closure learns `110010`, then `0111`, and drifts to `(0011)^n`. So a factor language
cannot prove the lemma. The missing fact is relational: how many pairs remain in the run below the hole compared
with the counter that pops them. That needs a counter-against-run comparison, the same kind of step that is
missing elsewhere on the board.
