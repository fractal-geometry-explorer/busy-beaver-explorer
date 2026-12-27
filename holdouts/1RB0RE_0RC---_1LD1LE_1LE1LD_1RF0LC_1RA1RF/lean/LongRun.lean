import Far

/-!
# A long run without a halt

`runs_of_far`: when the fast engine for the list program (`Far.lean`, written by hand in the folder of
1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF) reports `N` steps from the first right turn of this machine,
this machine does not halt within `N` steps from blank tape.  `blank_runs_1e12` applies it by compiled evaluation
(`native_decide`); `LongRun15.lean` goes to `10^15`.  Checked by
`python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py 1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF`.
-/

namespace H75625

open TM

theorem runs_of_far {ks : List Nat} {N f : Nat} (h : far ks N f (.EO 1 2 true) 0 = true) : ∃ c, steps N init = some c := by
  obtain ⟨c, hc⟩ := far_steps h
  have h1 : steps (12 + N) init = some c := steps_seq trans start hc
  rw [Nat.add_comm] at h1
  exact steps_le trans h1

/-- The first `10^12` steps, about half a minute. -/
theorem blank_runs_1e12 : ∃ c, steps (10 ^ 12) init = some c :=
  runs_of_far (ks := [11, 8, 6]) (f := 10 ^ 9) (by native_decide)

end H75625
