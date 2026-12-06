import KR8_00

/-!
# The twelve cycle rules, checked by the kernel alone

The same runs as in `ExecData.lean` (`ruleOK_of_run`), with `decide +kernel` in place of `native_decide`; the long
one (`rule8`, 201,007 moves) in 41 pieces (`KR8_00.lean`).  `T_ok_kernel` is `T_ok` without `native_decide`.
-/

namespace H65826

open TM

theorem rule0_ok_kernel : RuleOK rule0 := ruleOK_of_run T0_ok 762 (by decide +kernel)
theorem rule1_ok_kernel : RuleOK rule1 := ruleOK_of_run T0_ok 2235 (by decide +kernel)
theorem rule2_ok_kernel : RuleOK rule2 := ruleOK_of_run T0_ok 762 (by decide +kernel)
theorem rule3_ok_kernel : RuleOK rule3 := ruleOK_of_run T0_ok 2055 (by decide +kernel)
theorem rule4_ok_kernel : RuleOK rule4 := ruleOK_of_run T0_ok 422 (by decide +kernel)
theorem rule5_ok_kernel : RuleOK rule5 := ruleOK_of_run T0_ok 2389 (by decide +kernel)
theorem rule6_ok_kernel : RuleOK rule6 := ruleOK_of_run T0_ok 762 (by decide +kernel)
theorem rule7_ok_kernel : RuleOK rule7 := ruleOK_of_run T0_ok 2235 (by decide +kernel)
theorem rule8_run_kernel :
    run T0 201007 ⟨[], symK false 0 rule8, .E⟩ = some ⟨[], symK true 0 rule8, .E⟩ := by
  have e0 : (⟨[], symK false 0 rule8, .E⟩ : SCfg) = KR8_00.s0 := by decide +kernel
  have e1 : (⟨[], symK true 0 rule8, .E⟩ : SCfg) = KR8_00.s41 := by decide +kernel
  rw [e0, e1]
  exact KR8_00.part

theorem rule8_ok_kernel : RuleOK rule8 := ruleOK_of_run T0_ok 201007 rule8_run_kernel
theorem rule9_ok_kernel : RuleOK rule9 := ruleOK_of_run T0_ok 2583 (by decide +kernel)
theorem rule10_ok_kernel : RuleOK rule10 := ruleOK_of_run T0_ok 570 (by decide +kernel)
theorem rule11_ok_kernel : RuleOK rule11 := ruleOK_of_run T0_ok 3255 (by decide +kernel)

theorem T_ok_kernel : T.OK := by
  refine ⟨shRTbl_ok, shLTbl_ok, ?_⟩
  intro t ht
  simp only [T, List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨rule0_ok_kernel, by decide⟩
  · exact ⟨rule1_ok_kernel, by decide⟩
  · exact ⟨rule2_ok_kernel, by decide⟩
  · exact ⟨rule3_ok_kernel, by decide⟩
  · exact ⟨rule4_ok_kernel, by decide⟩
  · exact ⟨rule5_ok_kernel, by decide⟩
  · exact ⟨rule6_ok_kernel, by decide⟩
  · exact ⟨rule7_ok_kernel, by decide⟩
  · exact ⟨rule8_ok_kernel, by decide⟩
  · exact ⟨rule9_ok_kernel, by decide⟩
  · exact ⟨rule10_ok_kernel, by decide⟩
  · exact ⟨rule11_ok_kernel, by decide⟩

end H65826
