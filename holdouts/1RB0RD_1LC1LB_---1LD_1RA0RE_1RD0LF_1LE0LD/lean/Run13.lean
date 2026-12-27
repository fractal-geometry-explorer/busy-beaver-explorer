import Part1
import Part2
import Part3
import Part4
import Part5
import Part6
import Part7
import Part8
import Part9
import Part10

/-! The ten parts put together.  Checked by `check_long.sh`. -/

namespace H180739

open TM

theorem at_end : At place10 :=
  at_start.part part1 |>.part part2 |>.part part3 |>.part part4 |>.part part5 |>.part part6 |>.part part7 |>.part part8 |>.part part9
    |>.part part10

/-- **No halt within 10^13 steps from blank tape.** -/
theorem runs_long : ∃ c, steps 10000000000000 init = some c := at_end.runs (by decide)

end H180739

#print axioms H180739.runs_long
