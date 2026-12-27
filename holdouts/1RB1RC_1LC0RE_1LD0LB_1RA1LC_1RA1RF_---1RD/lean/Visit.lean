import Frame

/-! # From visit to visit

A visit is `0^inf D> 0 (11)^(n+1) R` (block of `n + 1` pairs).  The head crosses the block, works in the region `R` and comes back onto the
last cell of the block (the `1` of its last pair `01`).  If the work in the region, started in state A with a `1`
on its left, ends on that cell without ever going further left (stated for every tape `L` beyond it), it does not
depend on the block length, and:

* coming back in state D, the next visit has one pair more in its block (`n + 2` pairs after `n + 1`) and region `R'` (`visit_next`);
* coming back in state C (an event), the next visit has block 1 and region `(01)^(n+1) 0 R'` (`visit_event`).

Written by hand; the same text for the three machines of the family.  Kernel only. -/

namespace H136824

open TM

/-- A visit: the left end, the head on the 0 before the block `(11)^n`, the region `R` beyond. -/
def visit (n : Nat) (R : Tape) : Config := ⟨blank, cons false (rep n [true, true] R), .D⟩

theorem visit_next {n k : Nat} {R R' : Tape}
    (h : ∀ L : Tape, steps k ⟨cons true L, R, .A⟩ = some ⟨L, cons true R', .D⟩) :
    steps (4 * (n + 1) + 1 + k + (2 * n + 4)) (visit (n + 1) R) = some (visit (n + 2) R') := by
  have h1 := out (n + 1) R
  have h2 := h (cons false (rep n [true, false] (cons true blank)))
  have h3 := home n R'
  have e : rep (n + 1) [true, false] (cons true blank) = cons true (cons false (rep n [true, false] (cons true blank))) := rfl
  rw [e] at h1
  have e2 : cons false (cons true (cons true (cons true (cons true (rep n [true, true] R'))))) =
      cons false (rep (n + 2) [true, true] R') := rfl
  rw [e2] at h3
  exact steps_seq trans (steps_seq trans h1 h2) h3

theorem visit_event {n k : Nat} {R R' : Tape}
    (h : ∀ L : Tape, steps k ⟨cons true L, R, .A⟩ = some ⟨L, cons true R', .C⟩) :
    steps (4 * (n + 1) + 1 + k + (2 * n + 5)) (visit (n + 1) R) =
      some (visit 1 (cons false (cons true (cons false (rep n [true, false] R'))))) := by
  have h1 := out (n + 1) R
  have h2 := h (cons false (rep n [true, false] (cons true blank)))
  have h3 := event n R'
  have e : rep (n + 1) [true, false] (cons true blank) = cons true (cons false (rep n [true, false] (cons true blank))) := rfl
  rw [e] at h1
  exact steps_seq trans (steps_seq trans h1 h2) h3

end H136824
