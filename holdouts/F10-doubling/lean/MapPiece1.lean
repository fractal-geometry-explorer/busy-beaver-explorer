import MapStates

/-! Pieces 1, 5, ... of the long run, by `native_decide`. Written by `py/map_pieces.py`. -/

namespace F10

theorem piece1 : piece 1000000 2500 saved 1 = true := by native_decide

theorem piece5 : piece 1000000 2500 saved 5 = true := by native_decide

theorem piece9 : piece 1000000 2500 saved 9 = true := by native_decide

theorem piece13 : piece 1000000 2500 saved 13 = true := by native_decide

theorem piece17 : piece 1000000 2500 saved 17 = true := by native_decide

theorem piece21 : piece 1000000 2500 saved 21 = true := by native_decide

theorem piece25 : piece 1000000 2500 saved 25 = true := by native_decide

theorem piece29 : piece 1000000 2500 saved 29 = true := by native_decide

end F10
