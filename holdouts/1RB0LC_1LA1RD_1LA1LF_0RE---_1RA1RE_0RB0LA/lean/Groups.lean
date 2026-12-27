import Round

/-!
# Groups of walls, one at a time

`Round.lean` stops at the first bad meeting.  `py/groups.py` goes on: it cuts the tape into groups of walls with settled tokens between them,
and works out each group by itself.  This is the reason that it may do so.  A row `R` that holds a group of walls and the tokens behind it is followed for `m` visits,
while of the rest of the tape only the number `k` of visits that come through is kept.  In a bad meeting `k` falls behind `m`.  The result holds for every
rest, so the rest can be worked out later (`group_alone`), and the same is true for `j` walls that are sent into the row (`group_sent`).
When a group and the next one touch, they are one row, and the same theorems hold for it.
-/

namespace H124153

open TM Piece

/-- `m` visits to a row; the second number counts the visits that came through to the rest. -/
def alone (f : Nat) : Nat → Row × Nat → Option (Row × Nat)
  | 0, a => some a
  | m + 1, a => (trip (unknown fun _ => blank) f a.1 a.2).bind (alone f m)

theorem follows_same (Y Y' : Nat → Tape) (g : Row → Nat → Option (Info Nat)) (R : Row) (i : Nat) :
    follows (unknown Y) g R i = follows (unknown Y') g R i := rfl

theorem fronts_same (Y Y' : Nat → Tape) (g : Row → Nat → Option (Info Nat)) : ∀ (m : Nat) (R : Row) (i : Nat),
    frontsOf (unknown Y) g m R i = frontsOf (unknown Y') g m R i
  | 0, _, _ => rfl
  | m + 1, R, i => by
    unfold frontsOf
    rw [follows_same Y Y']
    exact congrArg _ (funext fun a => fronts_same Y Y' g m a.1 a.2)

/-- The rules never look at an unknown rest. -/
theorem rules_same (Y Y' : Nat → Tape) (f : Nat) : info (unknown Y) f = info (unknown Y') f ∧ trip (unknown Y) f = trip (unknown Y') f := by
  induction f with
  | zero => exact ⟨rfl, rfl⟩
  | succ f ih =>
    have e : ∀ g, follows (unknown Y) g = follows (unknown Y') g := fun _ => rfl
    have e2 : ∀ g, frontsOf (unknown Y) g = frontsOf (unknown Y') g := fun g => funext fun m => funext fun R => funext fun i => fronts_same Y Y' g m R i
    have e3 : (unknown Y).visit = (unknown Y').visit := rfl
    constructor
    · funext R i
      unfold info
      simp only [ih.1, ih.2, e]
    · funext R i
      unfold trip
      simp only [ih.1, ih.2, e2, e3]

/-- **A group by itself.** -/
theorem group_alone {Y : Nat → Tape} (hY : ∀ i, Next (Y i) (Y (i + 1))) (f : Nat) : ∀ (m : Nat) {a b : Row × Nat}, alone f m a = some b →
    Nexts m (a.1.on (Y a.2)) (b.1.on (Y b.2))
  | 0, a, b, h => by cases h; exact .zero _
  | m + 1, a, b, h => by
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.mp h
    rw [(rules_same _ Y f).2] at hc
    exact .succ (trip_sound (unknown_sound hY) hc) (group_alone hY f m h)

/-- **Walls that are sent into a row**, from the rest of the row alone. -/
theorem group_sent {Y : Nat → Tape} (hY : ∀ i, Next (Y i) (Y (i + 1))) (f j : Nat) {R R' : Row} {i k : Nat}
    (h : frontsOf (unknown Y) (info (unknown Y) f) j R i = some (R', k)) : Fronts j (R.on (Y i)) (R'.on (Y k)) :=
  frontsOf_sound (unknown_sound hY) (sound (unknown_sound hY) f).1 j R i _ h

/-- A bad meeting: after three visits the rest has had only one. -/
example : alone 50 3 ([N 0, tok 0, tok 0, tok 0, tok 1, tok 1, tok 1, tok 1], 0)
    = some ([tok 1, tok 0, tok 0, tok 0, tok 0, U, tok 0, tok 1, tok 1, tok 1], 1) := by decide +kernel

#print axioms group_alone

end H124153
