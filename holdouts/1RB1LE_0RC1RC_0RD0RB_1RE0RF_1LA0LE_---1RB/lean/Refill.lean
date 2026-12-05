import Rules

/-! The refill: one countdown round runs on three kinds of fuel (blank tape, a gap of 0s, a solid run of 1s), and
`k` rounds compose, for every `k` and every tape `L` to the left and `R` to the right (`blank_jump`, `gap_jump`,
`ones_jump`).  The accelerated simulator `py/msim.py` uses exactly these jumps.  Written by hand on top of the
generated rounds in `Rules.lean`. -/

namespace H2090

open TM

/-- The left part of a countdown from its marker on: `L 0 0 1 (10)^A 0 0 (10)^b` (cells left to right). -/
def U (A b : Nat) (L : Tape) : Tape :=
  rep b [false, true] (cons false (cons false (rep A [false, true] (cons true (cons false (cons false L))))))

/-- Six 0s of a gap. -/
abbrev six : List Bool := [false, false, false, false, false, false]

theorem rot (b : Nat) (Z : Tape) : cons false (rep b [true, false] (cons true Z)) = rep (b + 1) [false, true] Z := by
  have h := rep_rotate b [false] [true, false] [false, true] rfl (app [true] Z)
  simp only [app_cons, app_nil] at h
  rw [h]
  exact rep_app_comm b [false, true] Z

/-- The end of a round on blank tape or in a gap, re-bracketed: the right run has gained three copies of `10` and
the marker has moved two cells right. -/
theorem norm3 (a b : Nat) (L : Tape) :
    cons false (cons true (cons false (cons true (cons false (rep (b) [true, false] (cons true (cons false (cons false (rep (a) [false, true] (cons true (cons false (cons false (cons true (cons true (L)))))))))))))))
      = U a (b + 3) (cons true (cons true L)) := by
  rw [rot]
  rfl

/-- The end of a round against a run of 1s, re-bracketed: the right run has gained one copy of `10`. -/
theorem norm1 (a b : Nat) (L : Tape) :
    cons false (cons true (rep (b) [false, true] (cons false (cons true (cons false (cons false (rep (a) [false, true] (cons true (cons false (cons false (cons true (cons true (L)))))))))))))
      = U a (b + 2) (cons true (cons true L)) := by
  have h := rep_app_comm b [false, true] (cons false (cons false (rep (a) [false, true] (cons true (cons false (cons false (cons true (cons true (L)))))))))
  simp only [app_cons, app_nil] at h
  rw [h]
  rfl

/-- Steps of `k` rounds on blank tape or in a gap, from the middle run `(10)^(a+k)` and the right run `(10)^b`
(closed form, checked in `py/msim.py`: `k (4a + 8b + 30) + 14 k^2 - 10 k`). -/
def gcost : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => (4 * (a + k) + 8 * b + 34) + gcost k a (b + 3)

/-- Steps of `k` rounds against a run of 1s (closed form `k (4a + 8b + 30) + 6 k^2 - 2 k`, with the right run
`(10)^(b+1)` at the start). -/
def ocost : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => (4 * (a + k) + 8 * b + 34) + ocost k a (b + 1)

theorem rep_tt (k : Nat) (L : Tape) : rep k [true, true] (cons true (cons true L)) = rep (k + 1) [true, true] L :=
  rep_app_comm k [true, true] L

/-- `k` rounds inside a gap of at least `6k` 0s: the middle run loses `k` copies of `10`, the right run gains `3k`,
the run of 1s on the left gains `2k` cells, and `6k` 0s of the gap are used. -/
theorem gap_jump (k : Nat) : ∀ (a b g : Nat) (L R : Tape),
    steps (gcost k a b) ⟨U (a + k) b L, cons true (cons true (rep (g + k) six R)), .A⟩
      = some ⟨U a (b + 3 * k) (rep k [true, true] L), cons true (cons true (rep g six R)), .A⟩ := by
  induction k with
  | zero => intro a b g L R; simp [gcost]
  | succ k ih =>
    intro a b g L R
    have h1 := gap_round (a + k) b (g + k) L R
    rw [norm3] at h1
    have h2 := ih a (b + 3) g (cons true (cons true L)) R
    rw [rep_tt, show b + 3 + 3 * k = b + 3 * (k + 1) by omega] at h2
    exact steps_seq trans h1 h2

/-- `k` rounds at the blank right end (`2k` visits). -/
theorem blank_jump (k : Nat) : ∀ (a b : Nat) (L : Tape),
    steps (gcost k a b) ⟨cons true (U (a + k) b L), blank, .E⟩
      = some ⟨cons true (U a (b + 3 * k) (rep k [true, true] L)), blank, .E⟩ := by
  induction k with
  | zero => intro a b L; simp [gcost]
  | succ k ih =>
    intro a b L
    have h1 := blank_round (a + k) b L
    rw [norm3] at h1
    have h2 := ih a (b + 3) (cons true (cons true L))
    rw [rep_tt, show b + 3 + 3 * k = b + 3 * (k + 1) by omega] at h2
    exact steps_seq trans h1 h2

/-- `k` rounds against a run of at least `2k + 3` 1s: two 1s per round become one copy of `10`. -/
theorem ones_jump (k : Nat) : ∀ (a b m : Nat) (L R : Tape),
    steps (ocost k a b) ⟨U (a + k) (b + 1) L, cons true (cons false (cons true (rep (m + k) [true, true] R))), .E⟩
      = some ⟨U a (b + 1 + k) (rep k [true, true] L), cons true (cons false (cons true (rep m [true, true] R))), .E⟩ := by
  induction k with
  | zero => intro a b m L R; simp [ocost]
  | succ k ih =>
    intro a b m L R
    have h1 := ones_round (a + k) b (m + k) L R
    rw [norm1] at h1
    have h2 := ih a (b + 1) m (cons true (cons true L)) R
    rw [rep_tt, show b + 1 + 1 + k = b + 1 + (k + 1) by omega] at h2
    exact steps_seq trans h1 h2

end H2090
