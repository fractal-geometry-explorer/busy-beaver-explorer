# A wider back window in `rleaccel_rec.py`

The back-symbol macro machine (`rleaccel.BackMacro`, PR 708) lets the head carry the block just behind it, so a sweep
that turns inside one block does not break a run. A turn that reaches two or more blocks back still costs several
macro steps and splits the runs it crosses. `BackMacro(m, k, w)` now carries the **w blocks behind the head**: the
combined state is `q << wk | backs` (nearest block in the low bits), and a transition runs the (w+1)k cells
`b_w .. b_1, block ahead` from the first cell of the block ahead until the head leaves them. Leaving by either side,
the block farthest from the exit is emitted onto the tape and the other w are carried, nearest the exit first.
w = 1 is the old machine (all 11,560 transitions of three machines at K = 1..4 are identical).

On the command line: `rleaccel_rec.py MACHINE 6b2` (blocks of 6, two blocks behind), `3b3`; `auto2` adds w = 2 to the
block-size probe.

**Carrying the block ahead** does not fit the run-length simulators: their transition reads the block in front of the
head from the tape. With a carried block ahead, the head after a turn would sit at the edge of the window, not between
a back part and an ahead part, so the state shape would not be preserved. Two blocks behind covers the same turns
from the other side: what a lookahead machine would see one step early, the back window sees one step later.

## Checks

- `tools/tests/test_rleaccel_rec.py`: tape, state, head position and step count against a direct run for w = 2 and 3
  at K = 1, 2, 3 on 9 machines to 3·10^5 steps; the BB(5) champion halts at 47,176,870 steps for w = 2, 3 at K = 1, 2, 3.
- Each of the four runs below was checked the same way to 5·10^6 steps at its K and w (11 to 53 jumps in that
  stretch), and each reproduces exactly with `--macro`.

## Sweep of the 608 holdouts

`backwindow-screen.tsv`: each machine at the K the PR 708 sweep chose, 5 s with one block behind and 5 s with two.
No halt and no non-halting verdict. The two-block window got more than 10 times further on 39 machines and less far
by that much on 51 (most of both on machines already past 10^1000, where the difference is speed, not a new rule).
Among the machines whose one-block run stayed below 10^200, it helped clearly on two and by 10^5 on three more.

`backwindow-30s.tsv`: the 20 machines that looked better, 30 s each with 1, 2 and 3 blocks behind:

| machine | K | 1 block | 2 blocks | 3 blocks |
|---|---|---|---|---|
| `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` | 6 | 10^258 | 10^1786 | 10^1241 |
| `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` | 6 | 10^264 | 10^1673 | 10^1284 |
| `1RB0RA_0RC0LB_1LD1RF_1LE1RA_1RD1RB_1LA---` | 5 | 10^12.4 | 10^18.4 | 10^17.8 |
| `1RB1LF_1RC1LD_1LB1LE_1LE0LD_0LA0RE_1RD---` | 5 | 10^13.0 | 10^17.8 | 10^17.8 |
| `1RB1LC_1LA1LD_1LD0LC_0LE0RD_1RA1LF_1RC---` | 5 | 10^13.1 | 10^17.9 | 10^17.9 |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | 3 | 10^177 | 10^189 | 10^214 |
| `1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD` | 3 | 10^150 | 10^181 | 10^197 |

The three K = 5 machines have deeper Quick_Sim runs already (10^33 to 10^37).

## Accelerated-run claims replaced (600 s runs)

| machine | before | now |
|---|---|---|
| `1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE` | 10^4679 (rleaccel.py, K 6, 601 s) | 10^21747 (K 6, 2 blocks behind, 42,840,000 macro steps) |
| `1RB0RC_1LC1RF_1RE0LD_1LC1LA_---1RD_0RB0RA` | 10^4051 (rleaccel.py, K 6, 600 s) | 10^21315 (K 6, 2 blocks behind, 41,680,000 macro steps) |
| `1RB0LD_1RC1RE_1LA0RA_1LE1LC_1RF1RC_---1RA` | 10^393 (K 3, back symbol, 201 s) | 10^934 (K 3, 3 blocks behind, 103,300,000 macro steps) |
| `1RB1RF_1LC1LF_---1LD_1LE0RA_1RE1LB_1RD0LD` | none in `accel_runs.json` | 10^909 (K 3, 3 blocks behind, 97,400,000 macro steps) |

The first two machines have deeper region-memo runs (10^27877 and 10^26604), which stay their deepest claims;
the table replaces only their `accel_runs.json` entries.
