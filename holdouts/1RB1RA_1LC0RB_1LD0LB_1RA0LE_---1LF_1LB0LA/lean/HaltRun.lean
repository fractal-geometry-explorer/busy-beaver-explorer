import Halt

/-!
# 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA halts

It halts in phase 15,932,931,654 = 32 * (2^28 + 229,468,658) + 5 + 1, with a zero block of some 9.3 * 10^9 binary
digits, so after about 10^(5.6 * 10^9) steps.  The check is evaluated by `native_decide`, which trusts the compiler.
Check with `check_halt.sh`, which loads the compiled code (about 1.5 hours, 4 cores, 10 GB).
-/

namespace H55074

/-- **The machine halts from blank tape.** -/
theorem halts : HaltsFromBlank := halts_of (by native_decide : run 28 229468658 5 = true)

end H55074
