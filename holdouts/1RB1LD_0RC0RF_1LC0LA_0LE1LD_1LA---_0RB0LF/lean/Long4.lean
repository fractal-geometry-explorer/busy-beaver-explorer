import Cost

/-! Pieces 7 and 8 of the run in `Long.lean`; see there. -/

set_option autoImplicit false

namespace H68273

theorem piece_7 : runC 536870912 [4, 1894734, 1095259272, 4439573727, 4558741336, 2] 0 =
    some ([301, 8035212, 799484089, 10967134449, 4], 2519014675318402375067308260) := by native_decide

theorem piece_8 : runC 536870912 [301, 8035212, 799484089, 10967134449, 4] 0 =
    some ([315, 3907995, 1260837150, 9531879523, 2656787302, 2], 3329245470374262490527740814) := by native_decide

end H68273
