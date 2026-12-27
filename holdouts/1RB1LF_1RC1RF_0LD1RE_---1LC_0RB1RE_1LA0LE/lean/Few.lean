import Doubling
import TM.History

/-!
# Few visits come near a halt

While the pool is even, the machine doubles `u` modulo `v` (`op` on `ev c u v`, Doubling.lean), and nothing else happens before an exact hit
`2u = v`.  So no halt comes without a hit first.  Here the runs start at the visits `T(c, 2p, b)`, that is at `u = b + 2`, `v = u + p + 1`, for
fixed `c` and `p` and any `b`.  The blank tape gives `p = 1`, `b = 0`.

Take two starts `u < u'` that make the same doublings and carries.  The first run always has the smaller `u` and at least as large a gap
`v - u` (`Ord`).  A hit needs `u = v - u`, which cannot hold in both runs (`ord_step`).

`few`: of all `b`, fewer than `3^(R + 1)` come to a hit within `R + 1` operations.  `safe`: a start without a hit never halts on the machine.
-/

set_option autoImplicit false

namespace H21883.Few

open TM TM.History

/-- One operation on an even pool; `none` is an exact hit. -/
def turn (x : Nat × Nat) : Option (Nat × Nat) :=
  if 2 * x.1 < x.2 then some (2 * x.1, x.2 + 1) else if x.2 < 2 * x.1 then some (2 * x.1 - x.2, x.2) else none

theorem link {c : Option Nat} {x y : Nat × Nat} (e : turn x = some y) : op (.ev c x.1 x.2) = some (.ev c y.1 y.2) := by
  obtain ⟨u, v⟩ := x
  simp only [turn] at e
  split at e
  · cases e; exact op_lt c u v ‹_›
  · split at e
    · cases e; exact op_gt c u v ‹_›
    · cases e

/-- The first state below the second. -/
def Ord (x y : Nat × Nat) : Prop := x.1 < y.1 ∧ y.2 + x.1 ≤ x.2 + y.1

def kind (x : Nat × Nat) : Nat := if 2 * x.1 < x.2 then 0 else 1

theorem kind_lt (x : Nat × Nat) : kind x < 2 := by unfold kind; split <;> omega

theorem ord_irr {x : Nat × Nat} : ¬ Ord x x := fun h => Nat.lt_irrefl _ h.1

/-- **One operation keeps the order, and not both runs have a hit.** -/
theorem ord_step {x y : Nat × Nat} (o : Ord x y) (hk : kind x = kind y) :
    (turn x = none → turn y = none → False) ∧ ∀ x' y', turn x = some x' → turn y = some y' → Ord x' y' := by
  obtain ⟨u, v⟩ := x
  obtain ⟨u', v'⟩ := y
  simp only [Ord] at o
  simp only [kind] at hk
  have g : 2 * u < v ↔ 2 * u' < v' := by
    repeat' split at hk
    all_goals omega
  simp only [turn]
  constructor
  · intro h h'
    repeat' split at h
    all_goals repeat' split at h'
    all_goals first | omega | (cases h; done) | (cases h'; done)
  · intro x' y' h h'
    repeat' split at h
    all_goals repeat' split at h'
    all_goals first | (exfalso; omega) | (cases h; cases h'; simp only [Ord]; omega) | (cases h; done) | (cases h'; done)

/-- **Few starts come to a hit.**  For every gap `d`: of all `u`, fewer than `3^(R + 1)` come from `(u, u + d)` to a hit within `R + 1`
operations. -/
theorem few (d R : Nat) : ∃ L : List Nat, L.length < 3 ^ (R + 1) ∧ ∀ u, Ends turn R (u, u + d) → u ∈ L := by
  obtain ⟨l, hl, L, a, b⟩ := count_all (turn := turn) Ord ord_irr kind_lt ord_step R (fun x => ∃ u, x = (u, u + d)) (by
    rintro x y ⟨u, rfl⟩ ⟨w, rfl⟩
    simp only [Ord]
    rcases Nat.lt_trichotomy u w with h | h | h
    · exact .inr (.inl (by omega))
    · exact .inl (by rw [h])
    · exact .inr (.inr (by omega)))
  refine ⟨L.map (·.1), by simp only [List.length_map]; exact Nat.lt_of_le_of_lt a hl, fun u h => ?_⟩
  exact List.mem_map.2 ⟨_, b _ ⟨⟨u, rfl⟩, h⟩, rfl⟩

theorem no_halt : ∀ (n : Nat) (c : Option Nat) (x : Nat × Nat), (∀ R, ¬ Ends turn R x) → opIter n (.ev c x.1 x.2) ≠ none
  | 0, _, _, _, h => by cases h
  | n + 1, c, x, v, h => by
    cases e : turn x with
    | none => exact v 0 e
    | some y =>
      rw [opIter, link e] at h
      exact no_halt n c y (fun R r => v (R + 1) (.inr ⟨y, e, r⟩)) h

/-- **No halt without a hit.**  If the doubling from `T(c, 2p, b)` never comes to a hit, the machine never halts from that tape. -/
theorem safe (c : Option Nat) (p b : Nat) (hg : Good (.vis c (2 * p) b)) (v : ∀ R, ¬ Ends turn R (b + 2, b + 2 + (p + 1))) :
    ¬ Halts trans (Node.vis c (2 * p) b).cfg := by
  rw [halts_from _ hg, orbit_op _ hg, phi_ev (by omega)]
  rintro ⟨n, h⟩
  refine no_halt n c (b + 2, b + 2 + (p + 1)) v ?_
  rw [← h]; congr 2; dsimp only; omega

#print axioms few
#print axioms safe

end H21883.Few
