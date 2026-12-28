import Far

/-!
# No halt for a long time, machine by machine: the run that remembers every crossing

Each theorem says that the machine in its name makes `10^e` steps from blank tape without halting, by the run on shared trees of blocks of `K`
cells (`no_halt_shared K`, see `Far.lean` and `TM/SharedTape.lean`).  Evaluated by compiled code: `check.py --runs SharedRuns.lean` checks the theorems one
by one and writes `shared.csv`.  `Runs.lean` has the machines for which another run goes further.
-/

namespace Far

theorem «1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF» : NoHalt "1RB0LC_1RC1RA_1RD0RF_0LE---_1LA1LE_0RA1RF" 16 := no_halt_shared 15 (by native_decide)
theorem «1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA» : NoHalt "1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA" 14 := no_halt_shared 15 (by native_decide)
theorem «1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA» : NoHalt "1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA" 16 := no_halt_shared 15 (by native_decide)
theorem «1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---» : NoHalt "1RB0RC_1LC1LA_1RD0LB_1RE1RC_1RA0RF_1RC---" 12 := no_halt_shared 15 (by native_decide)
theorem «1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA» : NoHalt "1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA" 14 := no_halt_shared 15 (by native_decide)
theorem «1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE» : NoHalt "1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE" 14 := no_halt_shared 15 (by native_decide)
theorem «1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB» : NoHalt "1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB" 13 := no_halt_shared 15 (by native_decide)
theorem «1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF» : NoHalt "1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB1LF" 15 := no_halt_shared 15 (by native_decide)
theorem «1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC» : NoHalt "1RB1RA_1RC0RE_0RD1LE_0LE---_1LF0LC_0RA1LC" 15 := no_halt_shared 15 (by native_decide)
theorem «1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE» : NoHalt "1RB1RD_0RC0RD_0LD1LE_1LC0RB_1LF---_1LA0LE" 13 := no_halt_shared 15 (by native_decide)
theorem «1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF» : NoHalt "1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1RF" 16 := no_halt_shared 15 (by native_decide)
theorem «1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC» : NoHalt "1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC" 16 := no_halt_shared 15 (by native_decide)
theorem «1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE» : NoHalt "1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE" 14 := no_halt_shared 15 (by native_decide)

end Far
