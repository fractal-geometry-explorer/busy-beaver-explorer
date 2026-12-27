import SieveLoad
/-! Thresholds from 2500000000 up to 5000000000: a few minutes with compiled code (`check_long.sh`). -/
namespace TM.PowSieve
theorem part2 : Clear 2500000000 5000000000 := clear_of_sweep 2500000000 2500000000 (by native_decide)
end TM.PowSieve
