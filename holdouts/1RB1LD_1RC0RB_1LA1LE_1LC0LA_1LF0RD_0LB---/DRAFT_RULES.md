# Draft rule table: `1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F03. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A counter whose overflows at the left end grow a block by 6 cells and come exactly 4D + 36 steps apart, while a marker walks through a run of single 1s; epochs end at 2.5·10^4, 4.9·10^5 and 7.8·10^9 without the block falling back. Accelerated run: no halt in 1.16e10 steps.

**Why a rule table is or is not there yet.** No direct-run table.

Direct run: too few events.

Accelerated run: too few events (setting 6b, 10^7 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---` and `python3 tools/ruledraft/deepview.py 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---`.
