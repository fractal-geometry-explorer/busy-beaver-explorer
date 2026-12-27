import S0
import S15728640
import S31457280
import S47185920
import S62914560
import S78643200
import S94371840
import S110100480
import S125829120
import S141557760
import S157286400
import S173015040
import S188743680
import S204472320
import S220200960
import S235929600
import Tail

namespace H58953

theorem reach_to_15728640 : Reach 15728640 (absP P0) (absP B15728640) := reach_0

theorem reach_to_31457280 : Reach 31457280 (absP P0) (absP B31457280) :=
  (Reach.trans reach_to_15728640 (reach_15728640 : Reach (15728639 + 1) _ _) : Reach (15728640 + (15728639 + 1)) _ _)

theorem reach_to_47185920 : Reach 47185920 (absP P0) (absP B47185920) :=
  (Reach.trans reach_to_31457280 (reach_31457280 : Reach (15728639 + 1) _ _) : Reach (31457280 + (15728639 + 1)) _ _)

theorem reach_to_62914560 : Reach 62914560 (absP P0) (absP B62914560) :=
  (Reach.trans reach_to_47185920 (reach_47185920 : Reach (15728639 + 1) _ _) : Reach (47185920 + (15728639 + 1)) _ _)

theorem reach_to_78643200 : Reach 78643200 (absP P0) (absP B78643200) :=
  (Reach.trans reach_to_62914560 (reach_62914560 : Reach (15728639 + 1) _ _) : Reach (62914560 + (15728639 + 1)) _ _)

theorem reach_to_94371840 : Reach 94371840 (absP P0) (absP B94371840) :=
  (Reach.trans reach_to_78643200 (reach_78643200 : Reach (15728639 + 1) _ _) : Reach (78643200 + (15728639 + 1)) _ _)

theorem reach_to_110100480 : Reach 110100480 (absP P0) (absP B110100480) :=
  (Reach.trans reach_to_94371840 (reach_94371840 : Reach (15728639 + 1) _ _) : Reach (94371840 + (15728639 + 1)) _ _)

theorem reach_to_125829120 : Reach 125829120 (absP P0) (absP B125829120) :=
  (Reach.trans reach_to_110100480 (reach_110100480 : Reach (15728639 + 1) _ _) : Reach (110100480 + (15728639 + 1)) _ _)

theorem reach_to_141557760 : Reach 141557760 (absP P0) (absP B141557760) :=
  (Reach.trans reach_to_125829120 (reach_125829120 : Reach (15728639 + 1) _ _) : Reach (125829120 + (15728639 + 1)) _ _)

theorem reach_to_157286400 : Reach 157286400 (absP P0) (absP B157286400) :=
  (Reach.trans reach_to_141557760 (reach_141557760 : Reach (15728639 + 1) _ _) : Reach (141557760 + (15728639 + 1)) _ _)

theorem reach_to_173015040 : Reach 173015040 (absP P0) (absP B173015040) :=
  (Reach.trans reach_to_157286400 (reach_157286400 : Reach (15728639 + 1) _ _) : Reach (157286400 + (15728639 + 1)) _ _)

theorem reach_to_188743680 : Reach 188743680 (absP P0) (absP B188743680) :=
  (Reach.trans reach_to_173015040 (reach_173015040 : Reach (15728639 + 1) _ _) : Reach (173015040 + (15728639 + 1)) _ _)

theorem reach_to_204472320 : Reach 204472320 (absP P0) (absP B204472320) :=
  (Reach.trans reach_to_188743680 (reach_188743680 : Reach (15728639 + 1) _ _) : Reach (188743680 + (15728639 + 1)) _ _)

theorem reach_to_220200960 : Reach 220200960 (absP P0) (absP B220200960) :=
  (Reach.trans reach_to_204472320 (reach_204472320 : Reach (15728639 + 1) _ _) : Reach (204472320 + (15728639 + 1)) _ _)

theorem reach_to_235929600 : Reach 235929600 (absP P0) (absP B235929600) :=
  (Reach.trans reach_to_220200960 (reach_220200960 : Reach (15728639 + 1) _ _) : Reach (220200960 + (15728639 + 1)) _ _)

theorem reach_to_245194932 : Reach 245194932 (absP P0) (absP B245194932) :=
  (Reach.trans reach_to_235929600 (reach_235929600 : Reach (9265331 + 1) _ _) : Reach (235929600 + (9265331 + 1)) _ _)

/-- The last stretch from the list state after 245194932 list steps, evaluated by compiled code. -/
theorem tail_245194932 : firstRun B245194932 = true := by native_decide

/-- **1RB0LE_1RC1RB_1RD0RA_0RE---_1LF1LA_1LA1LF halts from blank tape.** -/
theorem halts : HaltsFromBlank := halts_of_chain 245194932 B245194932 reach_to_245194932 (tail_halts _ tail_245194932)

end H58953

#print axioms H58953.halts
