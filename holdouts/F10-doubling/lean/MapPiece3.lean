import MapStates

/-! Pieces 3, 7, ... of the long run, by `native_decide`. Written by `py/map_pieces.py`. -/

namespace F10

theorem piece3 : piece 1000000 2500 saved 3 = true := by native_decide

theorem piece7 : piece 1000000 2500 saved 7 = true := by native_decide

theorem piece11 : piece 1000000 2500 saved 11 = true := by native_decide

theorem piece15 : piece 1000000 2500 saved 15 = true := by native_decide

theorem piece19 : piece 1000000 2500 saved 19 = true := by native_decide

theorem piece23 : piece 1000000 2500 saved 23 = true := by native_decide

theorem piece27 : piece 1000000 2500 saved 27 = true := by native_decide

end F10
