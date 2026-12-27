import MapStates

/-! Pieces 2, 6, ... of the long run, by `native_decide`. Written by `py/map_pieces.py`. -/

namespace F10

theorem piece2 : piece 1000000 2500 saved 2 = true := by native_decide

theorem piece6 : piece 1000000 2500 saved 6 = true := by native_decide

theorem piece10 : piece 1000000 2500 saved 10 = true := by native_decide

theorem piece14 : piece 1000000 2500 saved 14 = true := by native_decide

theorem piece18 : piece 1000000 2500 saved 18 = true := by native_decide

theorem piece22 : piece 1000000 2500 saved 22 = true := by native_decide

theorem piece26 : piece 1000000 2500 saved 26 = true := by native_decide

end F10
