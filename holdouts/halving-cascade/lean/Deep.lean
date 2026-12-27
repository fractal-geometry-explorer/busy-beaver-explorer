import Rhythms

/-!
# Long runs of the nine machines from blank tape, without a halt

Written by `py/deep.py`.  Evaluated with `native_decide` on the simulator proved exact in `Ground.lean`; `check_deep.sh` loads
compiled code for it.
-/

namespace Deep

open TM Core Ground Nine

/-- A machine makes `N` steps if its mirror image does. -/
theorem of_mir {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {q : Q} {N : Nat}
    (h : ∃ c, steps (mir δ) N (blankCfg q) = some c) : ∃ c, steps δ N (blankCfg q) = some c := by
  obtain ⟨c, hc⟩ := h
  have := steps_mir (mir δ) N (blankCfg q)
  rw [mirC_blank, mir_mir, hc] at this
  exact ⟨_, this⟩

/-- `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` -/
theorem H5380_runs : ∃ c, steps H5380 1000000000000 (blankCfg .A) = some c :=
  runs_of_makes H5380r (by native_decide : H5380run 1000000000000 = true)

/-- `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` -/
theorem H144929_runs : ∃ c, steps H144929 1000000000000 (blankCfg .A) = some c :=
  of_mir (runs_of_makes H144929r (by native_decide : H144929run 1000000000000 = true))

/-- `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` -/
theorem H78071_runs : ∃ c, steps H78071 1000000000000 (blankCfg .A) = some c :=
  runs_of_makes H78071r (by native_decide : H78071run 1000000000000 = true)

/-- `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` -/
theorem H25733_runs : ∃ c, steps H25733 1000000000000 (blankCfg .A) = some c :=
  of_mir (runs_of_makes H25733r (by native_decide : H25733run 1000000000000 = true))

/-- `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` -/
theorem H173888_runs : ∃ c, steps H173888 1000000000000 (blankCfg .A) = some c :=
  runs_of_makes H173888r (by native_decide : H173888run 1000000000000 = true)

/-- `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` -/
theorem H129932_runs : ∃ c, steps H129932 1000000000000 (blankCfg .A) = some c :=
  runs_of_makes H129932r (by native_decide : H129932run 1000000000000 = true)

/-- `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` -/
theorem H51276_runs : ∃ c, steps H51276 1000000000000 (blankCfg .A) = some c :=
  runs_of_makes H51276r (by native_decide : H51276run 1000000000000 = true)

/-- `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` -/
theorem H111043_runs : ∃ c, steps H111043 1000000000000 (blankCfg .A) = some c :=
  runs_of_makes H111043r (by native_decide : H111043run 1000000000000 = true)

/-- `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` -/
theorem H28668_runs : ∃ c, steps H28668 100000000 (blankCfg .A) = some c :=
  runs_of_makes H28668r (by native_decide : H28668run 100000000 = true)

#print axioms H5380_runs

end Deep
