import Machine
import Parity
import Inside

/-!
# What a sweep from the left edge must meet to halt

Hand-written.  Heights are distances from the left edge at the last visit there.  `halt_needs_01`: if the machine halts before it comes
back to the left edge, then at that visit the tape had a 0 at an even height with a 1 right of it.
`cross_grid`: in state C at an even height the head runs over any row of the pairs 01 and 11 without turning, and changes each into the other.
-/

namespace H60438

open TM

/-- No pair 01 at the even places of r. -/
def No01 (r : Tape) : Prop := ∀ k, r (2 * k) = false → r (2 * k + 1) = false

/-- After the first 1 of a pair, in state A, C or E. -/
def evens : List Nat := [12, 14, 16, 18, 20, 22]

theorem evens_first : ∀ s ∈ evens, ∀ x, goes x s 24 = false := by decide +kernel

def pairOK (x y : Bool) : Bool :=
  (!x && y) || evens.all fun s => (List.range 25).all fun u => !goes x s u ||
    (List.range 25).all fun t => !goes y u t || evens.contains t

theorem pair_ok : ∀ x y : Bool, pairOK x y = true := by decide +kernel

theorem evens_pair (x y : Bool) (hxy : x = false → y = false) (s : Nat) (hs : s ∈ evens) (u t : Nat)
    (h1 : goes x s u = true) (h2 : goes y u t = true) : t ∈ evens := by
  have h := pair_ok x y
  have h0 : (!x && y) = false := by cases x <;> simp_all
  simp only [pairOK, h0, Bool.false_or, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_iff_mem] at h
  rcases h s hs u (goes_lt h1) with h | h
  · simp [h1] at h
  · rcases h t (goes_lt h2) with h | h
    · simp [h2] at h
    · exact h

theorem No01.drop {r : Tape} (h : No01 r) : No01 (tail (tail r)) := fun k => h (k + 1)

theorem no01_safe : ∀ (n : Nat) (r : Tape), No01 r → ∀ s ∈ evens, ¬ Path r s n 24
  | 0, r, _, s, hs, p => by
    rcases path_inv p with ⟨_, h⟩ | ⟨_, _, h, _⟩
    · subst h; revert hs; decide
    · omega
  | 1, r, _, s, hs, p => by
    rcases path_inv p with ⟨h, _⟩ | ⟨u, k, hk, h1, p⟩
    · omega
    · rcases path_inv p with ⟨_, h⟩ | ⟨_, _, h, _⟩
      · subst h; rw [evens_first s hs] at h1; exact absurd h1 (by decide)
      · omega
  | n + 2, r, hr, s, hs, p => by
    rcases path_inv p with ⟨h, _⟩ | ⟨u, k, hk, h1, p⟩
    · omega
    · rcases path_inv p with ⟨h, _⟩ | ⟨v, k', hk', h2, p'⟩
      · omega
      · obtain rfl : k' = n := by omega
        exact no01_safe k' _ hr.drop v (evens_pair _ _ (hr 0) s hs u v h1 h2) p'

/-- From the left edge (height 0) in state A, C or E, on a tape without 01 at even heights, there is no halt before the head goes
left of that edge.  Nothing is assumed about the cells left of it. -/
theorem no_halt_front {L R : Tape} {q : St} (hq : q = .A ∨ q = .C ∨ q = .E) (hR : No01 R) {m : Nat} {c : Config}
    (h : Above 0 ⟨L, R, q⟩ m c) : trans c.st (c.r 0) ≠ none := by
  refine no_halt_now (good_above h ⟨2, .floor 2 L (by omega), fun n => no01_safe n R hR _ ?_⟩)
  rcases hq with rfl | rfl | rfl <;> simp [evens, num]

/-- The same read the other way: a halt before the next visit needs a 0 at an even height with a 1 right of it. -/
theorem halt_needs_01 {L R : Tape} {q : St} (hq : q = .A ∨ q = .C ∨ q = .E) {m : Nat} {c : Config}
    (h : Above 0 ⟨L, R, q⟩ m c) (hh : trans c.st (c.r 0) = none) : ∃ k, R (2 * k) = false ∧ R (2 * k + 1) = true := by
  apply Classical.byContradiction
  intro hn
  refine no_halt_front hq (fun k h0 => ?_) h hh
  cases h1 : R (2 * k + 1) with
  | false => rfl
  | true => exact absurd ⟨k, h0, h1⟩ hn

/-- A row of pairs b1 in front of R. -/
def grid : List Bool → Tape → Tape
  | [], R => R
  | b :: bs, R => cons b (cons true (grid bs R))

/-- In state C the head runs over a row of pairs b1 and flips every b. -/
theorem cross_grid (bs : List Bool) (L R : Tape) :
    steps (2 * bs.length) ⟨L, grid bs R, .C⟩ = some ⟨(bs.foldl (fun l b => cons true (cons (!b) l)) L), R, .C⟩ := by
  induction bs generalizing L with
  | nil => rfl
  | cons b bs ih =>
    rw [show 2 * (b :: bs).length = 2 * bs.length + 1 + 1 by simp; omega]
    cases b <;> exact ih _

end H60438

#print axioms H60438.halt_needs_01
#print axioms H60438.cross_grid
