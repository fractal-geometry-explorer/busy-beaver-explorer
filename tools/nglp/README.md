# nglp: a counter on top of an n-gram closed set, found by linear programming

**Result (25 December 2026): sound on the controls, stronger than plain n-grams on random machines, and it proves none
of the 458 open holdouts.** `tools/wfar/` searches weighted automata with up to 4 states a side and suggested weights
on top of a large generated automaton as the next step. This is that step.

## Method

1. Run the machine W steps. From that configuration build the usual n-gram closed set: contexts (n cells on the
   left, state, cell under the head, n cells on the right) and the sets of n-cell windows on each side. With `tag`
   each cell also carries the state that wrote it.
2. No halting context in the set: the machine is proved (plain n-gram CPS).
3. Otherwise, for every halting context, look for weights: one per left window, one per right window, one per context.
   `Phi` of a configuration is the sum over all windows of its tape plus the weight of its context. Blank windows
   weigh 0. Three conditions, all linear: no step between contexts of the set lowers `Phi`; for the halting context,
   `Phi` is at most a constant `c` whatever tape the window sets allow around it (one potential per window);
   the starting configuration has `Phi >= c + 1`. Then that context is never reached.

For a fixed closed set the linear program (HiGHS) decides whether such weights exist. The solution is in floating
point: a positive answer would still need an exact rational check, which was never needed because there was none.

`python3 nglp.py TNF n W tag` tests one machine (needs numpy, scipy, highspy). `sweep.py` runs a list.

## Runs

| machines | widths n (W = 20,000) | proved |
|---|---|---|
| 1 random + 56 benchmark machines that halt (started before the halt) | 3 to 6 | 0, as it must be |
| 62 random machines that n = 4 does not prove and that run 100,000 steps | 4 (W = 5,000) | 21 |
| 102 benchmark machines that do not halt | 3, 4 tagged, 5, 6 tagged, 8 | 0 |
| 458 open holdouts | 3 and 4 plain and tagged, 5 tagged, 6, 7 | 0 |
| 227 of them whose width-7 program finished | 9 | 0 |

The 21 random machines are all proved by plain windows of width 8 with tags too, so there is no example yet where the weights
are essential. For the open holdouts the program is infeasible for all 458 at widths 3 and 4 plain and 3 tagged. Wider sets were
cut off at 15,000 contexts (width 9: 40,000): 28 machines at width 4 tagged, 199 at 5 tagged, 18 at 6, 231 at 7
and 122 of 227 at 9. A few programs hit the time limit of 20 or 40 s (1, 15 and 5 at widths 4 tagged, 6 and 9).

Infeasible means: no single linear count of windows of this width separates the halting context from the run. It
says nothing about counts that are not linear (products, powers), which is what most of these machines keep.
