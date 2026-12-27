import SieveLoad
/-! Thresholds from 600 up to 2500000000: a few minutes with compiled code (`check_long.sh`). -/
namespace TM.PowSieve
theorem part1 : Clear 600 2500000000 := clear_of_sweep 600 2499999400 (by native_decide)
end TM.PowSieve
