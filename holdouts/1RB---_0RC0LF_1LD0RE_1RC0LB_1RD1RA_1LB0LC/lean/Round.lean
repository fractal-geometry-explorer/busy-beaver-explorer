import Start

/-! # One unit of the counter of 1RB---_0RC0LF_1LD0RE_1RC0LB_1RD1RA_1LB0LC, for any list

`shift_gen` moves one entry of the list on the right to the left, `term_turn_gen` turns at the terminator. Put
together over the whole list, and followed by the complementing pass back, they give one closed rule: the list comes
back unchanged, the two runs at the boundary become entries with one `001` more, and the counter behind the
terminator loses one `001`. The rule holds for every list of odd entries whose last entry is at least 3, for any tape
on the left and for any tape behind the first `001` of the counter, and the number of steps is exact. A simulator can
therefore jump over the whole list, however long it is (`cpp/round_sim.cpp`). -/

namespace H29687

open TM

/-- The head in state `q` on the nearest cell of the left word `W`, with `Y` to the right. -/
def onLeft (W Y : Tape) (q : St) : Config := ⟨tail W, cons (W 0) Y, q⟩

theorem leftC_block (L Y : Tape) :
    steps 6 (onLeft (app [false, true, true, false, true, true] L) Y .C) =
      some (onLeft L (app [false, false, true, false, false, true] Y) .C) := rfl

theorem leftF_block (L Y : Tape) :
    steps 6 (onLeft (app [false, true, true, false, true, true] L) Y .F) =
      some (onLeft L (app [false, false, true, false, false, true] Y) .F) := rfl

theorem leftC_sep (L Y : Tape) :
    steps 4 (onLeft (app [false, true, true, true] L) Y .C) =
      some (onLeft L (app [false, false, false, true] Y) .C) := rfl

theorem leftC_run : ∀ (u : Nat) (L Y : Tape),
    steps (6 * u) (onLeft (rep u [false, true, true, false, true, true] L) Y .C) =
      some (onLeft L (rep u [false, false, true, false, false, true] Y) .C)
  | 0, _, _ => rfl
  | u + 1, L, Y => by
    rw [show 6 * (u + 1) = 6 + 6 * u by omega]
    have h := leftC_run u L (app [false, false, true, false, false, true] Y)
    rw [rep_app_comm] at h
    exact steps_seq trans (leftC_block _ Y) h

theorem leftF_run : ∀ (u : Nat) (L Y : Tape),
    steps (6 * u) (onLeft (rep u [false, true, true, false, true, true] L) Y .F) =
      some (onLeft L (rep u [false, false, true, false, false, true] Y) .F)
  | 0, _, _ => rfl
  | u + 1, L, Y => by
    rw [show 6 * (u + 1) = 6 + 6 * u by omega]
    have h := leftF_run u L (app [false, false, true, false, false, true] Y)
    rw [rep_app_comm] at h
    exact steps_seq trans (leftF_block _ Y) h

/-- The entry `0 (001)^(2w+1)` in front of `X`. -/
def ent (w : Nat) (X : Tape) : Tape :=
  cons false (rep w [false, false, true, false, false, true] (cons false (cons false (cons true X))))

/-- A list of entries `0 (001)^(2w+1)`, nearest first, in front of `X`. -/
def entries : List Nat → Tape → Tape
  | [], X => X
  | w :: E, X => ent w (entries E X)

/-- The boundary shape `1 1 D> 0 1 (001)^(2u) 1 (001)^(2v)` in front of `X`. -/
def bound (u v : Nat) (L X : Tape) : Config :=
  ⟨cons true (cons true L), cons false (cons true (rep u [false, false, true, false, false, true] (cons true
    (rep v [false, false, true, false, false, true] X)))), .D⟩

/-- The last run before the terminator is not the shortest possible one. -/
def lastOk : Nat → List Nat → Prop
  | v, [] => 0 < v
  | _, w :: E => lastOk w E

/-- Steps of one round. -/
def roundSteps : Nat → Nat → List Nat → Nat
  | u, v, [] => 12 * u + 24 * v + 13
  | u, v, w :: E => 12 * u + 12 * v + 10 + roundSteps v w E

/-- The end of the pass back over the block that one transfer step leaves on the left. -/
theorem leftC_entry (u : Nat) (L Y : Tape) :
    steps (6 * u + 4) (onLeft (rep u [false, true, true, false, true, true] (app [false, true, true, true] L)) Y .C) =
      some (onLeft L (ent u Y) .C) := by
  refine steps_seq trans (leftC_run u _ Y) ((leftC_sep L _).trans ?_)
  unfold ent
  rw [← rot001]
  rfl

/-- **One unit of the counter.** From the boundary shape with the list `E` of odd entries, the terminator `0 1` and a
counter `001 R`, the machine reaches state C on the nearest cell of the left tape `L`; to the right stand the entries
`(001)^(2u+1)` and `(001)^(2v+1)`, the same list `E`, the terminator, and `R`. -/
theorem round : ∀ (E : List Nat) (u v : Nat) (L R : Tape), lastOk v E →
    steps (roundSteps u v E) (bound u v L (entries E (cons false (cons true (cons false (cons false (cons true R))))))) =
      some (onLeft L (ent u (ent v (entries E (cons false (cons true R))))) .C)
  | [], u, 0, L, R, h => absurd h (Nat.lt_irrefl 0)
  | [], u, v + 1, L, R, _ => by
    have h1 := term_turn_gen u v L R
    have h2 : steps 3 (⟨cons true (cons true (rep (v + 1) [false, true, true, false, true, true] (cons true
          (rep u [false, true, true, false, true, true] (app [false, true, true, true] L))))),
        cons false (cons false (cons true R)), .C⟩ : Config) =
        some (onLeft (rep (v + 1) [false, true, true, false, true, true] (cons true
          (rep u [false, true, true, false, true, true] (app [false, true, true, true] L))))
          (cons false (cons false (cons true (cons false (cons true R))))) .F) := rfl
    have h3 := leftF_run (v + 1) (cons true
          (rep u [false, true, true, false, true, true] (app [false, true, true, true] L)))
          (cons false (cons false (cons true (cons false (cons true R)))))
    have h4 : ∀ W Y : Tape, steps 1 (onLeft (cons true W) Y .F) = some (onLeft W (cons false Y) .C) := fun _ _ => rfl
    have h5 := steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) (h4 _ _)) (leftC_entry u L _)
    have e : roundSteps u (v + 1) [] = 6 * u + 18 * v + 23 + 3 + 6 * (v + 1) + 1 + (6 * u + 4) := by
      simp only [roundSteps]; omega
    rw [e]
    exact h5
  | w :: E, u, v, L, R, h => by
    have h1 := shift_gen u v w L (entries E (cons false (cons true (cons false (cons false (cons true R))))))
    have h2 := round E v w (rep u [false, true, true, false, true, true] (app [false, true, true, true] L)) R h
    have h3 := steps_seq trans (steps_seq trans h1 h2) (leftC_entry u L _)
    have e : roundSteps u v (w :: E) = 6 * u + 12 * v + 6 + roundSteps v w E + (6 * u + 4) := by
      simp only [roundSteps]; omega
    rw [e]
    exact h3

/-- The number of steps in closed form: `13 + 12 u + 24 v + 24 (sum of E) + 10 (length of E)`. -/
theorem roundSteps_eq : ∀ (E : List Nat) (u v : Nat),
    roundSteps u v E = 13 + 12 * u + 24 * v + 24 * E.sum + 10 * E.length
  | [], u, v => by simp [roundSteps]; omega
  | w :: E, u, v => by
    simp only [roundSteps, roundSteps_eq E v w, List.sum_cons, List.length_cons]; omega

end H29687

#print axioms H29687.round
#print axioms H29687.roundSteps_eq
