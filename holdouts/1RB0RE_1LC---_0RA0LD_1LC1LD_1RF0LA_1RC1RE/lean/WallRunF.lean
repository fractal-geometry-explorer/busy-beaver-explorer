import WallRun

/-! No halt in the first `10^16` steps (`native_decide`, 17 to 27 minutes with compiled code). -/

theorem TM.WallRows.far_F : NoHalt "1RB1RF_0RC0LE_1RD0RF_1LB---_1LB1LE_1RA0LC" 16 := noHalt_F (by native_decide)
#print axioms TM.WallRows.far_F
