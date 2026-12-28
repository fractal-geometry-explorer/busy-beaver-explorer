import Mirror
import P75625.Far

/-!
# A long run without a halt

`runs_of_far`: when the fast engine for the list program (`Far.lean`, written by hand in the folder of
1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF) reports `N` steps from the first right turn of this machine (which is that
machine in a mirror, started in state D),
this machine does not halt within `N` steps from blank tape.  `blank_runs_1e12` applies it by compiled evaluation
(`native_decide`); `LongRun15.lean` goes to `10^15`.  Checked by
`python3 holdouts/1RB0RE_0RC---_1LD1LE_1LE1LD_1RF0LC_1RA1RF/py/far_check.py 1RB1RA_1LC0RF_1LD1LC_1LE0LB_0LF---_1RA1RB`.
-/

namespace H7085

open TM

theorem runs_of_far {ks : List Nat} {N f : Nat} (h : H75625.far ks N f (.EO 5 6 false) 0 = true) :
    ∃ c, steps N init = some c := by
  obtain ⟨c, hc⟩ := H75625.far_steps h
  have h1 : H75625.steps (46 + N) (blankCfg .D) = some c := steps_seq H75625.trans start_pascal hc
  have h2 := mirror_steps (46 + N) (blankCfg .D)
  rw [h1, mirrorCfg_blank, Nat.add_comm] at h2
  exact steps_le trans h2

/-- The first `10^12` steps, about half a minute. -/
theorem blank_runs_1e12 : ∃ c, steps (10 ^ 12) init = some c :=
  runs_of_far (ks := [11, 8, 6]) (f := 10 ^ 9) (by native_decide)

end H7085
