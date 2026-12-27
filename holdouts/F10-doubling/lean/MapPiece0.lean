import MapStates

/-! Pieces 0, 4, ... of the long run, by `native_decide`. Written by `py/map_pieces.py`. -/

namespace F10

theorem piece0 : piece 1000000 2500 saved 0 = true := by native_decide

theorem piece4 : piece 1000000 2500 saved 4 = true := by native_decide

theorem piece8 : piece 1000000 2500 saved 8 = true := by native_decide

theorem piece12 : piece 1000000 2500 saved 12 = true := by native_decide

theorem piece16 : piece 1000000 2500 saved 16 = true := by native_decide

theorem piece20 : piece 1000000 2500 saved 20 = true := by native_decide

theorem piece24 : piece 1000000 2500 saved 24 = true := by native_decide

theorem piece28 : piece 1000000 2500 saved 28 = true := by native_decide

end F10
