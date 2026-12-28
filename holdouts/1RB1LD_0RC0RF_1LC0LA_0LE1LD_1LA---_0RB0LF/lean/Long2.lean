import Cost

/-! Pieces 3 and 4 of the run in `Long.lean`; see there. -/

set_option autoImplicit false

namespace H68273

theorem piece_3 : runC 536870912 [7072, 159627349, 3212253826, 6] 0 =
    some ([41086558, 3311849094, 1700713155], 391845153957437541325562442) := by native_decide

theorem piece_4 : runC 536870912 [41086558, 3311849094, 1700713155] 0 =
    some ([1026708, 755517271, 999142685, 4979286101, 2], 758205973029183656286346860) := by native_decide

end H68273
