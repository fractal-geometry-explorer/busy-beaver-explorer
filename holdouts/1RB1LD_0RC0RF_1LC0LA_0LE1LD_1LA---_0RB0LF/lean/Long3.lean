import Cost

/-! Pieces 5 and 6 of the run in `Long.lean`; see there. -/

set_option autoImplicit false

namespace H68273

theorem piece_5 : runC 536870912 [1026708, 755517271, 999142685, 4979286101, 2] 0 =
    some ([68, 57978585, 1108971262, 7248437046, 4], 1232805419791645161355175778) := by native_decide

theorem piece_6 : runC 536870912 [68, 57978585, 1108971262, 7248437046, 4] 0 =
    some ([4, 1894734, 1095259272, 4439573727, 4558741336, 2], 1829553512765048717283699660) := by native_decide

end H68273
