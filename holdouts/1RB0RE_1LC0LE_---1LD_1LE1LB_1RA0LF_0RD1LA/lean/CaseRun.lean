import CaseTable

/-!
# The next visit in every row of the table

`kinds_ok` is checked by compiled code (`native_decide`, `check_cases.sh`).  `next_home` is the statement for one row.
-/

namespace H39050.Cases

open TM Lists Fast Phases
open Endings (Far)

theorem kinds_ok : closes kinds = true := by native_decide

/-- For every kind of junk in the table, every row that is not left out, and all sizes `v`. -/
theorem next_home {k : Bool × List It × List Nat} (hk : k ∈ kinds) {m : Nat} (hm : m < 84) (hb : m ∉ k.2.2)
    {X : Nat → List Nat} {M : Nat} (hX : k.1 = true → Far X M) (he : k.1 = false → ∀ n, X n = []) (v : Env) :
    ∃ (l : List It) (v' : Env) (c : Nat), c ≤ M → Gos (home (den v (X 0) (start m k.2.1))) (home (den v' (X c) l)) :=
  visit kinds_ok hk hm hb hX he v

/-- What a row stands for: the front list, then N = 12 j + 18 + m % 12, then the junk. -/
theorem start_den (m : Nat) (J : List It) (v : Env) (r : List Nat) :
    den v r (start m J) = den v (0 :: 0 :: (6 * (2 * v 0 + 3) + m % 12) :: den v r J) (front (m / 12)) := by
  show den v r (front _ ++ _) = _
  rw [den_app]
  show den v (0 :: 0 :: (6 * (2 * (1 * v 0 + 0) + 3) + m % 12) :: den v r J) _ = _
  simp only [Nat.one_mul, Nat.add_zero]

end H39050.Cases

#print axioms H39050.Cases.next_home
