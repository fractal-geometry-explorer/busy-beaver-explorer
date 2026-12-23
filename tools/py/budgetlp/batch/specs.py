"""The counter maps of the batch: machine, Lean definition, start state (a Lean expression).

One entry per map that is proved in Lean to decide (or to follow) the machine's run and whose state is a
fixed tuple of counters with a finite control. `file` names the Lean file whose definitions win when a name
is defined twice in the folder. Maps whose state holds a list, or whose rules multiply two counters or use
2^k with k a counter, are listed in NOT_EXPRESSIBLE with the reason.
"""
from ..lin import Cons

SPECS = [
    dict(m="1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD", entry="mstep", file="MapThm.lean", start="(7, 1, false)"),
    dict(m="1RB---_1LC0LD_0RF0LD_0LE0RA_0LC1RA_1RC1RD", entry="next", file="Map.lean", start="(.one, 0)",
         note="the closed-form part of the hybrid map: `none` is a halt or a region start the map does not cover "
              "(those are run step by step in Lean, from a table we do not read)"),
    dict(m="1RB0LB_1LC0RE_1LA1LD_0LC---_0RB0RF_1RE1RB", entry="next", file="DMMap.lean", start="start"),
    dict(m="1RB0LC_0LC0RF_1RD1LC_0RA1LE_---0LD_1LF1LA", entry="next", file="Map.lean", start="(1, 1, 4)"),
    dict(m="1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA", entry="next", file="DeepMindMap.lean", start="start"),
    dict(m="1RB0LC_1LC0RD_1LF1LA_1LB1RE_1RB1LE_---0LE", entry="next", file="Map.lean", start="(15, 7, 7, 1)"),
    dict(m="1RB0LD_0RC1RB_0RD0RA_1LE0RD_1LF---_0LA1LA", entry="next", file="DeepMindMap.lean", start="start"),
    dict(m="1RB0LD_1RC1RA_1LD0RB_1LE1LA_1RF0RC_---1RE", entry="mstep", file="Macro.lean", start="M0"),
    dict(m="1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---", entry="next", file="DeepMindMap.lean", start="start"),
    dict(m="1RB0LD_1RC1RF_1LA0RA_0LA0LE_1LD1LA_0RB---", entry="next", file="Reduce.lean", start="(0, 0)",
         note="the two-counter reduction (z, y) of the same machine"),
    dict(m="1RB0LE_1LC1RA_1RA1LD_0LC0LA_0RE1RF_0RC---", entry="next", file="DMMap.lean", start="start"),
    dict(m="1RB0LF_1RC1RA_0RD0RB_1LE---_0LA1LE_1RD1LA", entry="F", file="Map.lean", start=".s 7"),
    dict(m="1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB", entry="f", file="Map.lean", start="(3, 1)"),
    dict(m="1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC", entry="f", file="Map.lean", start="(2, 2)"),
    dict(m="1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD", entry="next", file="Phases.lean", start=".y 3 0 5"),
    dict(m="1RB0RD_0RC1RE_1RD0LA_1LE1LC_1RF0LD_---0RA", entry="next", file="Map.lean", start="(14, 5)"),
    dict(m="1RB0RE_1LC1LD_0RA0LD_1LB0LA_1RF1RA_---1LB", entry="next", file="Macro.lean", start="(0, 5)"),
    dict(m="1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB", entry="f", file="Macro.lean", start="4"),
    dict(m="1RB1LA_0LC0RC_1LE1RD_1RE1RC_1LF0LA_---1LE", entry="F", file="Reduction.lean", start="(0, 2)",
         bad_extra=[("s", lambda v: [Cons(v[0] - 1, "==")])],
         note="total map; the halting region p = 1 is added by hand"),
    dict(m="1RB1LA_1LC0RE_1LF1LD_1RE0LC_1LB1RA_---0LA", entry="next", file="Reset.lean", start="(4, 4, false)"),
    dict(m="1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC", entry="op", file="Rules.lean", start="(2, 9)"),
    dict(m="1RB1LC_1LC1RD_1LA0LB_0RB1RE_1RF0RA_---0RC", entry="next", file="Phases.lean", start=".e 1 0",
         note="the phase map of the same machine"),
    dict(m="1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD", entry="nxt", file="Model.lean", start=".X 2 0 2"),
    dict(m="1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC", entry="next", file="Round.lean", start="(8, 1)"),
    dict(m="1RB1LE_0LC0LB_1RD1LC_1RD1RA_1RF0LA_---1RE", entry="next", file="DMMap.lean", start="start"),
    dict(m="1RB1LE_1LB1LC_1RD0LE_---0RB_1RF1LA_0RA0RD", entry="next", file="DMMap.lean", start="start"),
    dict(m="1RB1LE_1LC0RA_0RF0LD_1LE1LA_1RC0LB_---1RC", entry="next", file="DMMap.lean", start="start"),
    dict(m="1RB1LE_1RC1RA_0LD1RB_1LE1LD_1RF0LA_---0RE", entry="next", file="Phases.lean", start=".r 0 2"),
    dict(m="1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA", entry="mapc", file="Map.lean", start="(74, 30)"),
    dict(m="1RB1LF_1RC1RF_0LD1RE_---1LC_0RB1RE_1LA0LE", entry="op", file="Doubling.lean", start="s0"),
    dict(m="1RB1RA_0LC0RE_1LF1LD_1LA0LA_1LC1RB_---1LC", entry="op", file="Doubling.lean", start="(0, 2, 5)"),
    dict(m="1RB1RA_0LC1LE_1LD1LC_1LA0LB_1LF1RE_---0RA", entry="nxt", file="Macro.lean", start="(2, 7)"),
    dict(m="1RB1RA_0RC1RC_1LD0LF_0LE1LE_1RA0LB_---0LC", entry="next", file="DMMap.lean", start="start"),
    dict(m="1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE", entry="next", file="Round.lean", start="(3, 1, false)"),
    dict(m="1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD", entry="next", file="Macro.lean", start="(.p, 3, 0)"),
    dict(m="1RB1RC_1LC1LE_1RA1RD_0RF0RE_1LA0LB_---1RA", entry="next", file="Macro.lean", start=".z 1"),
    dict(m="1RB1RD_0LC1RA_0RA1LC_1RA1LE_1RF0LD_---0RE", entry="next", file="Phases.lean", start=".a 0 0"),
    dict(m="1RB1RD_0LC1RA_1LA1LC_1RA1LE_1RF0LD_---0RE", entry="next", file="Phases.lean", start=".a 0 0"),
    dict(m="1RB1RD_0LC1RA_1RA1LC_0RB1LE_1RF0LD_---0RE", entry="next", file="Phases.lean", start=".r 0 2"),
    dict(m="1RB1RD_1LC0RD_1RF1RB_1LE0RA_0LB0LE_---0RC", entry="next", file="DMMap.lean", start="start"),
    dict(m="1RB1RE_1LC0RA_0RD1LB_---1RC_1LF1RE_0LB0LE", entry="f", file="Map.lean", start="(2, 1)"),
    dict(m="1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE", entry="next", file="Phases.lean", start=".g 0 1"),
    dict(m="1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB", entry="emap", file="Map.lean", start="(.D, 3, 0)"),
    dict(m="1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC", entry="next", file="EvState.lean", start="s0"),
    dict(m="1RB1RF_1LC1LF_0RE1LD_0LB1LD_---1RC_1RA0RD", entry="next", file="Phases.lean", start=".ps 0 2"),
]
