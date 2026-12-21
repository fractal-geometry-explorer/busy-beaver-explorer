import WalkMapKit
namespace H49767
open TM
open H49767Delta (Mode walkAux walk termO termQ termStop pv lower)
local notation "rf" => List.replicate

theorem map_1001h7_oo (β : Bool) (r : Nat) (Y : List Bool) (flag : Bool) (p d : Nat) :
    walkAux (pairsOf (β :: (rf (2 * r + 5) true ++ ([false, false] ++ Y)))) .O flag β 0 p d =
      walkAux (pairsOf Y) .Q true true 0 (p + 0 + 1 + (0 + (r + 2)) + 1)
        ((d * 2 ^ (5 * (0 + 1)) + termO 0) * 2 ^ (5 * (0 + (r + 2) + 1)) + termQ false (0 + (r + 2)) 0) := by
  rw [show 2 * r + 5 = 1 + 2 * (r + 2) by omega, ← List.replicate_append_replicate]
  show walkAux ((β, true) :: pairsOf (rf (2 * (r + 2)) true ++ ([false, false] ++ Y))) .O flag β 0 p d = _
  rw [pairsOf_rf]
  calc walkAux ((β, true) :: (rf (r + 2) (true, true) ++ pairsOf ([false, false] ++ Y))) .O flag β 0 p d
      = walkAux (rf (r + 2) (true, true) ++ ((false, false) :: pairsOf Y)) .Q false false 0 (p + 0 + 1)
          (d * 2 ^ (5 * (0 + 1)) + termO 0) := by cases β <;> rfl
    _ = walkAux ((false, false) :: pairsOf Y) .Q false false (0 + (r + 2)) (p + 0 + 1)
          (d * 2 ^ (5 * (0 + 1)) + termO 0) := walkAux_skip11 _ _ _ _ _ _ _
    _ = _ := rfl

end H49767
