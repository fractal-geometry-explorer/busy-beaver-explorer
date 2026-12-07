import TripE
import NormMap

/-!
# One step of the clean-up map is one or two trips (1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC)

Links `NormMap.g` (the clean-up map on the part above the trailing zero digits) to `TripE.trip_esend`. With the tail
`v = 3^j·u` (`tnum`, j trailing zero digits):

* **`norm_two`**: if `u % 3 = 2`, one trip gives `3^(j+1)·g u`;
* **`norm_one`**: if `u % 3 = 1`, two trips give `3^(j+1)·g u` (the first leaves the half digit).

Kernel only.
-/

namespace H154101

open TM

theorem tnum_zeros : ∀ (j m u : Nat) (R : Tape),
    tnum (j + m) (3 ^ j * u) R = twl (List.replicate j 1) (tnum m u R)
  | 0, m, u, R => by simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul]; rfl
  | j + 1, m, u, R => by
    have e : 3 ^ (j + 1) * u = 3 * (3 ^ j * u) := by rw [Nat.pow_succ, Nat.mul_comm (3 ^ j) 3, Nat.mul_assoc]
    rw [show j + 1 + m = (j + m) + 1 by omega, e]
    show app (cw ((3 * (3 ^ j * u)) % 3)) (tnum (j + m) ((3 * (3 ^ j * u)) / 3) R) = _
    rw [(by omega : (3 * (3 ^ j * u)) % 3 = 0), (by omega : (3 * (3 ^ j * u)) / 3 = 3 ^ j * u), tnum_zeros j m u R]
    rfl

theorem twl_ones_succ (j : Nat) (X : Tape) :
    twl (List.replicate (j + 1) 1) X = twl (List.replicate j 1) (app (cw 0) X) := by
  rw [List.replicate_succ', twl_append]; rfl

/-- `u % 3 = 2`: one trip is one step of `g`. -/
theorem norm_two (j n u : Nat) (R : Tape) (hu : u % 3 = 2) (h : u / 3 + 4 < 3 ^ n) :
    Trip (tnum (j + (n + 1)) (3 ^ j * u) R) (tnum (j + 1 + n) (3 ^ (j + 1) * NormMap.g u) R) := by
  have hg : NormMap.g u = u / 3 + 4 := by unfold NormMap.g; simp [hu]
  rw [tnum_zeros, tnum_zeros, twl_ones_succ, hg]
  have e : tnum (n + 1) u R = front .two n (u / 3) R := by
    show app (cw (u % 3)) _ = app (cw 2) _; rw [hu]
  rw [e]
  exact trip_esend j n (u / 3) .two R h

/-- `u % 3 = 1`: two trips (through the half digit) are one step of `g`. -/
theorem norm_one (j n u : Nat) (R : Tape) (hu : u % 3 = 1) :
    Trip (tnum (j + (n + 2)) (3 ^ j * u) R) (twl (List.replicate j 1) (front .half (n + 1) (u / 3) R)) ∧
    Trip (twl (List.replicate j 1) (front .half (n + 1) (u / 3) R))
      (tnum (j + 1 + (n + 1)) (3 ^ (j + 1) * NormMap.g u) R) := by
  have hg : NormMap.g u = u / 3 := by unfold NormMap.g; simp [hu]
  have e : tnum (n + 2) u R = front .one (n + 1) (u / 3) R := by
    show app (cw (u % 3)) _ = app (cw 1) _; rw [hu]
  refine ⟨?_, ?_⟩
  · rw [tnum_zeros, e]
    exact Trip.ones (trip_one n (u / 3) R) j
  · rw [tnum_zeros, twl_ones_succ, hg]
    exact Trip.ones (trip_half n (u / 3) R) j

end H154101
