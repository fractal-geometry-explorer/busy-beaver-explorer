import Ends

/-!
# The left run is used up first

`F L R p r` is the tape `L (10)^p D> 0 (10)^r R`.  When the left run is at least one pair (two for a separator of
ones) shorter than the right one, its separator goes, twice as many pairs stand on the right, and the head is at the
run further left:

* separator `0` (`L` may be blank, so this covers a tape with nothing further left):
  `L 0 (10)^p | (10)^r R` reaches `L | (10)^(2p) s (10)^(r-p) R` with `s = 1` for even `p`, `s = 0` for odd `p`;
* separator `1^(2j+1)`: `L 1^(2j+1) (10)^p | (10)^r R` reaches `L | (10)^(2p-1+j) s (10)^(r-p+1) R` with `s = 0` for
  even `p`, `s = 1` for odd `p`.

The length of the other parts of the tape plays no role, so these are rules on the list of runs.
`halt_before` puts one of them in front of `match_halts`: a halt is prepared when a run on the left is one pair shorter
than twice its neighbour.
-/

namespace H131324

open TM

theorem shift (n : Nat) (Z : Tape) :
    cons true (rep n [false, true] (cons false Z)) = rep (n + 1) [true, false] Z := by
  have h := rep_rotate n [true] [false, true] [true, false] rfl (cons false Z)
  exact h.trans (rep_app_comm n [true, false] Z)

theorem quads (u : Nat) (Z : Tape) :
    rep (2 * u + 1) [false, true, false, true] Z = rep (4 * u + 2) [false, true] Z := by
  rw [show 4 * u + 2 = 2 * (2 * u + 1) by omega]
  exact rep_double (2 * u + 1) [false, true] Z

theorem used0_even (L R : Tape) (t k : Nat) :
    Reach (F (cons false (cons false L)) R (2 * t + 2) (k + 2 * t + 3))
      (F (cons false L) (cons true (rep (k + 1) [true, false] R)) 0 (4 * t + 4)) := by
  have a := runs (cons false (cons false L)) R 0 (k + 2) t
  rw [show 0 + 2 * t + 2 = 2 * t + 2 by omega, show k + 2 + 2 * t + 1 = k + 2 * t + 3 by omega] at a
  refine a.join (reach_of (gone0_even k t L R) ?_)
  rw [quads]
  exact congrArg (fun Z => (⟨cons false L, cons false (cons true (cons false Z)), .D⟩ : Config))
    (shift (4 * t + 2) (cons true (rep (k + 1) [true, false] R)))

theorem used0_odd (L R : Tape) (t k : Nat) :
    Reach (F (cons false (cons false L)) R (2 * t + 3) (k + 2 * t + 3))
      (F (cons false L) (cons false (rep k [true, false] R)) 0 (4 * t + 6)) := by
  have a := runs (cons false (cons false L)) R 1 (k + 2) t
  rw [show 1 + 2 * t + 2 = 2 * t + 3 by omega, show k + 2 + 2 * t + 1 = k + 2 * t + 3 by omega] at a
  refine a.join (reach_of (gone0_odd k t L R) ?_)
  rw [pairs, show 2 * (2 * t + 1) = 4 * t + 2 by omega]
  exact congrArg (fun Z => (⟨cons false L, cons false (rep 3 [true, false] Z), .D⟩ : Config))
    (rep_app_comm (4 * t + 2) [true, false] (cons false (rep k [true, false] R)))

/-- A separator `1^(2j+1)` on the left. -/
def ones (j : Nat) (L : Tape) : Tape := cons true (rep j [true, true] (cons false L))

theorem used1_even (L R : Tape) (t j k : Nat) :
    Reach (F (ones j L) R (2 * t + 2) (k + 2 * t + 1))
      (F (cons false L) (cons false (rep k [true, false] R)) 0 (4 * t + j + 3)) := by
  have a := runs (ones j L) R 0 k t
  rw [show 0 + 2 * t + 2 = 2 * t + 2 by omega] at a
  refine a.join (reach_of (gone1_even j k t L R) ?_)
  rw [quads, ← rep_add, shift, show j + (4 * t + 2) + 1 = 4 * t + j + 3 by omega]
  rfl

theorem used1_odd (L R : Tape) (t j k : Nat) :
    Reach (F (ones j L) R (2 * t + 3) (k + 2 * t + 3))
      (F (cons false L) (cons true (rep (k + 1) [true, false] R)) 0 (4 * t + j + 5)) := by
  have a := runs (ones j L) R 1 (k + 2) t
  rw [show 1 + 2 * t + 2 = 2 * t + 3 by omega, show k + 2 + 2 * t + 1 = k + 2 * t + 3 by omega] at a
  refine a.join (reach_of (gone1_odd j k t L R) ?_)
  rw [quads]
  show (⟨_, cons false (cons true (rep j [false, true] (rep 2 [false, true] (rep (4 * t + 2) [false, true]
    (cons false (cons true (rep (k + 1) [true, false] R))))))), _⟩ : Config) = _
  rw [← rep_add, ← rep_add, shift, show j + 2 + (4 * t + 2) + 1 = 4 * t + j + 5 by omega]
  rfl

/-- One round before a halt: `(10)^(2p-1) 1 (10)^p D> 0 (10)^r R` with `p ≥ 3` odd, `r ≥ p` and only blank further left
halts, whatever `R` is (`p = 2t + 3`, `r = p + k`). -/
theorem halt_before (R : Tape) (t k : Nat) :
    Halts trans (F (ones 0 (cons true (rep (4 * t + 4) [false, true] blank))) R (2 * t + 3) (k + 2 * t + 3)) := by
  refine (used1_odd (cons true (rep (4 * t + 4) [false, true] blank)) R t 0 k).halts ?_
  have h := match_halts (cons false (rep k [true, false] R)) (2 * t + 1)
  rw [show 2 * (2 * t + 1) + 3 = 4 * t + 0 + 5 by omega] at h
  exact h

end H131324
