import Contact

/-! # Ten million moves of both holdouts with this table, without a halt, and the pattern after them

Evaluated with `native_decide`; `check_far.sh` loads compiled code for it (about 4 minutes). -/

namespace H40254

open TM

theorem blank_calm : calm 1 10000000 55380 = true := by native_decide

theorem sister_calm : calm 2 10000000 55870 = true := by native_decide

/-- **`1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` does not halt within 2^55,380 steps**, more than 10^16,670. -/
theorem blank_native : ∃ c, steps (2 ^ 55380) init = some c := blank_far (calm_far blank_calm)

/-- **`1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` does not halt within 2^55,870 steps**, more than 10^16,818. -/
theorem sister_native : ∃ c, TM.steps sis (2 ^ 55870) (blankCfg .A) = some c := sister_far (calm_far sister_calm)

/-- **If it ever halts, a contact comes after these 2^55,380 steps.** -/
theorem blank_contact_native (hh : HaltsFromBlank) : ∃ t c, 2 ^ 55380 ≤ t ∧ steps t init = some (Sk.cfg c) ∧ Contact c :=
  blank_contact blank_calm hh

theorem sister_contact_native (hh : TM.Halts sis (blankCfg .A)) :
    ∃ t c, 2 ^ 55870 ≤ t ∧ (TM.steps sis t (blankCfg .A)).map ren = some (Sk.cfg c) ∧ Contact c :=
  sister_contact sister_calm hh

#print axioms blank_contact_native
#print axioms sister_contact_native
#print axioms blank_native
#print axioms sister_native

end H40254
