import SieveLoad
/-! Thresholds from 5000000000 up to 7500000000: a few minutes with compiled code (`check_long.sh`). -/
namespace TM.PowSieve
theorem part3 : Clear 5000000000 7500000000 := clear_of_sweep 5000000000 2500000000 (by native_decide)
end TM.PowSieve
