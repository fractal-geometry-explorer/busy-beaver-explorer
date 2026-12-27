import DigitNum

/-!
# 1RB0LE_0RC1RC_0RD1LA_1LD0LA_1LF1LC_---0LA: no halt in the first 10^14,700 steps

80,000 turns of the proved map from `F 1 1 0`, reading b in blocks of base-3 digits (`far` in `DigitFast.lean`),
evaluated by `native_decide` with compiled code loaded (`check_long.sh`).
-/

namespace H133227

theorem no_halt_long : ∃ c, steps longN init = some c :=
  no_halt_of_far (by native_decide : longOK = true)

end H133227
