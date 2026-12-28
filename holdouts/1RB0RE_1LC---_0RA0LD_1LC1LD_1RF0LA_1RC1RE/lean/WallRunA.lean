import WallRun

/-! No halt in the first `10^16` steps (`native_decide`, 17 to 27 minutes with compiled code). -/

theorem TM.WallRows.far_A : NoHalt "1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE" 16 := noHalt_A (by native_decide)
#print axioms TM.WallRows.far_A
