import Far

/-!
# No halt in the first 10^12 steps, for machines on whose tapes nothing repeats

For these machines the simulators behind `Runs.lean` gain little. Each theorem is the run on chunks of 16 cells of `TM/ChunkRun.lean`,
about 2·10^9 steps a second. `check.py --runs Chunks.lean` checks them one by one and writes `chunks.csv`.
-/

namespace Far

theorem «1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC» : NoHalt "1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC" 12 := no_halt_chunk (by native_decide)
theorem «1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA» : NoHalt "1RB0LD_0RC1RA_1RD1RB_1RE1LE_1LF0LA_---1LA" 12 := no_halt_chunk (by native_decide)
theorem «1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---» : NoHalt "1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---" 12 := no_halt_chunk (by native_decide)
theorem «1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---» : NoHalt "1RB0LE_1RC1RA_1RD0RF_1RE0RA_1LA1LD_1RA---" 12 := no_halt_chunk (by native_decide)
theorem «1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD» : NoHalt "1RB0RC_1LC0RB_1RE1LD_0LB0LF_---0RA_1LB1LD" 12 := no_halt_chunk (by native_decide)
theorem «1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC» : NoHalt "1RB0RE_1RC0RE_1LD1RB_1LA0LA_1RF0LC_---0RC" 12 := no_halt_chunk (by native_decide)
theorem «1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC» : NoHalt "1RB0RF_1LC1RD_1LA1LC_1RA1RE_1RB0RB_---0LC" 12 := no_halt_chunk (by native_decide)
theorem «1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---» : NoHalt "1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---" 12 := no_halt_chunk (by native_decide)
theorem «1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---» : NoHalt "1RB0RF_1RC0RD_1LD1LB_1RE0LC_1RA1RD_1RD---" 12 := no_halt_chunk (by native_decide)
theorem «1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA» : NoHalt "1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA" 12 := no_halt_chunk (by native_decide)
theorem «1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE» : NoHalt "1RB1LB_1LC0LD_---1LD_1RE0LA_0RF1RD_1RA1RE" 12 := no_halt_chunk (by native_decide)
theorem «1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA» : NoHalt "1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA" 12 := no_halt_chunk (by native_decide)
theorem «1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB» : NoHalt "1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB" 12 := no_halt_chunk (by native_decide)
theorem «1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---» : NoHalt "1RB1RE_1LC0RA_1LD1LB_1LE0LF_1LA0LB_1LB---" 12 := no_halt_chunk (by native_decide)
theorem «1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD» : NoHalt "1RB1RE_1RC0RF_1LD1RA_1LB1LD_1RC0RC_---0LD" 12 := no_halt_chunk (by native_decide)
theorem «1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE» : NoHalt "1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE" 12 := no_halt_chunk (by native_decide)

end Far
