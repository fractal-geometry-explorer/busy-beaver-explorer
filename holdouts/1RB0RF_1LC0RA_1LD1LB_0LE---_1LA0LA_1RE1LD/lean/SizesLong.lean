import Sizes

/-!
# The sizes of a block of zeros up to `10^10000`

The run of `Sizes.lean` with compiled code.  Not in `check.sh`: run `check_long.sh` (less than a minute for this file).
-/

set_option autoImplicit false

namespace H10442

open TM

/-- **The sizes up to `10^40`.**  403 of them halt, on every word that ends in a 1; and all but at most 3,224 are safe, on every word. -/
theorem sizes_40 :
    (∃ Y : List Nat, Y.length = 403 ∧ Y.Nodup ∧ ∀ s ∈ Y, s ≤ 10 ^ 40 + 1 ∧ ∀ w L, dec w = cons true L → Halts trans (enc ⟨.Z s :: w, 1, 0⟩)) ∧
    ∃ X : List Nat, X.length = 3224 ∧ ∀ s, 1 ≤ s → s ≤ 10 ^ 40 → s ∉ X → ∀ w, Safe s w :=
  (run 2660).count (F := 403) (by native_decide)

set_option exponentiation.threshold 40000 in
/-- **The sizes up to `10^10000`.**  161,118 of them halt, on every word that ends in a 1; and all but at most 1,288,944 are safe, on every word. -/
theorem sizes_10000 :
    (∃ Y : List Nat, Y.length = 161118 ∧ Y.Nodup ∧ ∀ s ∈ Y, s ≤ 10 ^ 10000 + 1 ∧ ∀ w L, dec w = cons true L → Halts trans (enc ⟨.Z s :: w, 1, 0⟩)) ∧
    ∃ X : List Nat, X.length = 1288944 ∧ ∀ s, 1 ≤ s → s ≤ 10 ^ 10000 → s ∉ X → ∀ w, Safe s w :=
  (run 1060000).count (F := 161118) (by native_decide)

end H10442

#print axioms H10442.sizes_40
#print axioms H10442.sizes_10000
