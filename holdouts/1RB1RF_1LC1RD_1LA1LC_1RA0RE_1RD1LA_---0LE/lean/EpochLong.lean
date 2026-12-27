import EpochRun

/-!
# 1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE: no halt in the first 10^11,817,000 steps, and 2^23 epochs in step

By the epoch map of `EpochMap.lean`, evaluated by `native_decide` with compiled code loaded (`check_long.sh`; about
3 minutes and 7 GB).
-/

namespace H38519

/-- 2^25 = 33,554,432 epochs pass without a halt. -/
theorem no_halt_long : ∃ c, steps longN init = some c :=
  no_halt_of_fast (f := 10000) (t := 25) (by native_decide : longOK = true)

/-- 2^23 = 8,388,608 epochs after gap 840 the machine and its twin are still in step: same gap, same tail, but for
the last cells of the tail, which were there at the start. -/
theorem in_step_long : ∃ X P,
    (HaltsFromBlank ↔ TM.Halts trans (S X (P ++ bottomThis))) ∧
    (TM.Halts twin (TM.blankCfg .D) ↔ TM.Halts trans (S X (P ++ bottomTwin))) :=
  in_step (t := 23) (by native_decide)

end H38519
