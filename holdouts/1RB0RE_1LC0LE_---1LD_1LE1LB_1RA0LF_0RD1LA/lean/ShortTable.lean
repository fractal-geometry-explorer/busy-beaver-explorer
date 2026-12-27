import Short

/-!
# The table of the short far block

Written by `py/short.py`; every row is one evaluation of `chain`, checked by the kernel (`short_table`).
-/

namespace H39050.Endings

def shorts : List Row := [
  ⟨[.n 6, .W .k, .n 4, .n 0, .n 0, .B 12], 1, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 0, .n 0, .B 13], 1, [.W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨[.n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .B 14], 1, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨[.n 6, .n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .B 15], 2, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 10, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 0, .n 0, .B 16], 1, [.W .k, .n 0, .n 0, .n 5, .n 4, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨[.n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .B 17], 4, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 13, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 0, .n 0, .B 18], 1, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 0, .n 0, .B 19], 1, [.W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨[.n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .B 20], 1, [.W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨[.n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .B 21], 3, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 15, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 0, .n 0, .B 22], 1, [.W .k, .n 0, .n 0, .n 5, .n 4, .n 5, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨[.n 6, .n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .B 23], 3, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 10, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 9, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 0, .n 0, .B 12, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 0, .n 0, .B 13, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨[.n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .B 14, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .B 15, .n 6, .n 10], 2, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .W (.h false), .n 0, .n 0, .L 0 1 0 45, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 0, .n 0, .B 16, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 4, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨[.n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .B 29, .n 6, .n 10], 4, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 10, .W (.h false), .n 0, .n 0, .L 0 1 0 65, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 0, .n 0, .B 18, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 0, .n 0, .B 19, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨[.n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .B 20, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .B 33, .n 6, .n 10], 3, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .W (.h false), .n 0, .n 0, .L 0 1 0 75, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 0, .n 0, .B 22, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 4, .n 5, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨[.n 6, .n 6, .n 6, .W .k, .n 4, .n 0, .n 0, .B 23, .n 6, .n 10], 3, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 10, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 40, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 12], 1, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 13], 1, [.W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 14], 1, [.W .k, .n 0, .n 0, .n 8, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 15], 2, [.W .k, .n 0, .n 0, .n 8, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 16], 1, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 4, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 17], 1, [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .W (.d false)], 5, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 18], 1, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 5, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 19], 1, [.W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .n 5, .F false], 1, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 20], 1, [.W .k, .n 0, .n 0, .n 8, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 21], 3, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 9, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 22], 1, [.W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 7, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 23], 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.d false)], 6, 1⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 12, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 0, .n 0, .n 5, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 13, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 14, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 8, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 15, .n 6, .n 10], 2, [.W .k, .n 0, .n 0, .n 8, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 16, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 4, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 17, .n 6, .n 10], 1, [.n 6, .n 6, .n 6, .n 6, .n 6, .n 6, .W .k, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 18, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 20, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 19, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 10, .n 5, .n 5, .n 5, .n 5, .F false, .n 6, .n 4, .n 5], 1, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 20, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 8, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 21, .n 6, .n 10], 3, [.W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 40, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 22, .n 6, .n 10], 1, [.W .k, .n 0, .n 0, .n 5, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 30, .n 6, .n 6], 4, 0⟩,
  ⟨[.n 6, .W .k, .n 4, .n 4, .n 0, .n 0, .B 23, .n 6, .n 10], 1, [.n 6, .n 6, .W .k, .n 0, .n 0, .n 5, .n 6, .n 6, .n 6, .W (.h false), .n 0, .n 0, .L 0 1 0 25, .n 6, .n 6], 4, 0⟩]

set_option maxRecDepth 1000000 in
/-- Every row, by the kernel. -/
theorem short_table : ∀ e ∈ shorts, e.good = true := by decide +kernel

theorem short_rows : ∀ d : Bool, ∀ b : Bool, ∀ s < 12,
    fitsS d b s shorts[(if d then 24 else 0) + (if b then 12 else 0) + s]? = true := by decide +kernel

end H39050.Endings
