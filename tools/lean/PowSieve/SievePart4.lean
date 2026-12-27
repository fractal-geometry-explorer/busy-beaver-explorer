import SieveLoad
/-! Thresholds from 7500000000 up to 10000000000: a few minutes with compiled code (`check_long.sh`). -/
namespace TM.PowSieve
theorem part4 : Clear 7500000000 10000000000 := clear_of_sweep 7500000000 2500000000 (by native_decide)
end TM.PowSieve
