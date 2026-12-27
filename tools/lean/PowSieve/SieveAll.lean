import SievePart1
import SievePart2
import SievePart3
import SievePart4
/-! No threshold `h t` with `600 ≤ t < 10^10` has a path of 101 steps of the map to it. -/
namespace TM.PowSieve
theorem clear_all : Clear 600 (10 ^ 10) := part1.join (part2.join (part3.join part4))
end TM.PowSieve
#print axioms TM.PowSieve.clear_all
