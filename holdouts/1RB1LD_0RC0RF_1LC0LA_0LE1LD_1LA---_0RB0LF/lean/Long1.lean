import Cost

/-! Pieces 1 and 2 of the run in `Long.lean`; see there. -/

set_option autoImplicit false

namespace H68273

theorem piece_1 : runC 536870912 [7, 2] 0 =
    some ([1768, 20857908, 1667248269, 6], 21887726661965885053629516) := by native_decide

theorem piece_2 : runC 536870912 [1768, 20857908, 1667248269, 6] 0 =
    some ([7072, 159627349, 3212253826, 6], 148508865227618979490292652) := by native_decide

end H68273
