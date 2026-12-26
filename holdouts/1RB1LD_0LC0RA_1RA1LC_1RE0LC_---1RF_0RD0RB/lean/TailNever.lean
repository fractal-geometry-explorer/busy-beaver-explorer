import TailStart

/-! The machine never halts from blank tape. The search is run by compiled evaluation (`native_decide`); it follows 93,629,375
claims, which takes about 45 minutes on four cores and 4 GB of memory with compiled code loaded (`tools/lean/check_native.sh`). -/

namespace H726.Tail

theorem search_checked : (search ⟨26, 40, 5⟩ 8192 256).isSome = true := by native_decide

end H726.Tail

namespace H726

/-- 1RB1LD_0LC0RA_1RA1LC_1RE0LC_---1RF_0RD0RB never halts from blank tape. -/
theorem never_halts : ¬ HaltsFromBlank := by
  obtain ⟨k, h⟩ := Option.isSome_iff_exists.1 Tail.search_checked
  exact Tail.never_halts h Tail.start

#print axioms never_halts

end H726
