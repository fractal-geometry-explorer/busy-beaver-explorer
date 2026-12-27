import WallRun

/-! No halt in the first `10^16` steps (`native_decide`, 17 to 27 minutes with compiled code). -/

theorem TM.WallRows.far_D : NoHalt "1RB1RA_0LC0RA_1LF0LD_1LE0RC_1LB1LD_1RB---" 16 := noHalt_D (by native_decide)
#print axioms TM.WallRows.far_D
