import Tail

/-!
# A trip is the block's E-send (1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC)

Read the tail lowest first with `cw`: digit 0 = `1001` (a row word), 1 = `1000`, 2 = `1011`; `mk d`: the word of d
with its first bit cleared (a mark). In this coding a trip (`Trip`, from `Tail.lean`) does what `Block.esend` does
to the block:

* it skips the zero digits (`Trip.ones`);
* at the lowest nonzero digit: 1 → h (the next word gets a mark: `tnumM`), h → 0 (the mark is taken off and the 1
  becomes 0), 2 → 0 with the number above it gaining 4: the digit's own cells count four increments
  (`0100 0101 0110 0111`), each an E-run `incE` (0 → 1 and 1 → 2 stop; 2 → `0110`, the next word is looked at in C
  and the run goes on in E; the way back in C restores `1001`).

**`trip_esend`**: `Trip (rows a (front x n v R)) (rows a (frontAfter x n (v + gain x) R))` for v + 4 < 3^n, with
`Lo`, `gain` from `Block.lean`. Kernel only.
-/

namespace H154101

open TM

/-- The tail digit words of this coding. -/
def cw : Nat → List Bool
  | 0 => [true, false, false, true]
  | 1 => [true, false, false, false]
  | _ => [true, false, true, true]

/-- A marked word. -/
def mk : Nat → List Bool
  | 0 => [false, false, false, true]
  | 1 => [false, false, false, false]
  | _ => [false, false, true, true]

/-- `v` with `n` digits, lowest first, in front of `R`. -/
def tnum : Nat → Nat → Tape → Tape
  | 0, _, R => R
  | n + 1, v, R => app (cw (v % 3)) (tnum n (v / 3) R)

/-- The same with the lowest word marked. -/
def tnumM : Nat → Nat → Tape → Tape
  | 0, _, R => R
  | n + 1, v, R => app (mk (v % 3)) (tnum n (v / 3) R)

theorem ce0 (L R : Tape) : steps 7 ⟨L, app (cw 0) R, .E⟩ = some (onL L (app (cw 1) R) .C) := rfl
theorem ce1 (L R : Tape) : steps 7 ⟨L, app (cw 1) R, .E⟩ = some (onL L (app (cw 2) R) .C) := rfl
theorem ce2 (d : Nat) (L R : Tape) :
    steps 4 ⟨L, app (cw (d + 2)) R, .E⟩ = some ⟨app [false, true, true, false] L, R, .C⟩ := rfl
theorem cpeek (d : Nat) (L R : Tape) : steps 1 ⟨L, app (cw d) R, .C⟩ = some (onL L (app (cw d) R) .D) := by
  rcases d with _ | _ | d <;> rfl
theorem cD (L R : Tape) :
    steps 1 (onL (app [false, true, true, false] L) R .D) = some ⟨app [true, true, true, false] L, R, .E⟩ := rfl
theorem cC (L R : Tape) :
    steps 4 (onL (app [true, true, true, false] L) R .C) = some (onL L (app (cw 0) R) .C) := rfl

/-- **An E-run adds 1** to the number (if it does not overflow). -/
theorem incE : ∀ (n v : Nat) (L R : Tape), v + 1 < 3 ^ n →
    Reaches ⟨L, tnum n v R, .E⟩ (onL L (tnum n (v + 1) R) .C)
  | 0, v, L, R, h => by simp at h
  | n + 1, v, L, R, h => by
    have hp : 3 ^ (n + 1) = 3 * 3 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    show Reaches ⟨L, app (cw (v % 3)) (tnum n (v / 3) R), .E⟩
      (onL L (app (cw ((v + 1) % 3)) (tnum n ((v + 1) / 3) R)) .C)
    rcases (by omega : v % 3 = 0 ∨ v % 3 = 1 ∨ v % 3 = 2) with h0 | h0 | h0
    · rw [h0, (by omega : (v + 1) % 3 = 1), (by omega : (v + 1) / 3 = v / 3)]
      exact R_of (ce0 _ _) (Reaches.refl _)
    · rw [h0, (by omega : (v + 1) % 3 = 2), (by omega : (v + 1) / 3 = v / 3)]
      exact R_of (ce1 _ _) (Reaches.refl _)
    · rw [h0, (by omega : (v + 1) % 3 = 0), (by omega : (v + 1) / 3 = v / 3 + 1)]
      have hv : v / 3 + 1 < 3 ^ n := by omega
      cases n with
      | zero => simp at hv
      | succ n =>
        show Reaches _ (onL L (app (cw 0) (tnum (n + 1) (v / 3 + 1) R)) .C)
        exact R_of (ce2 0 L _) (R_of (cpeek _ _ _) (R_of (cD _ _)
          ((incE (n + 1) (v / 3) _ R hv).trans (R_of (cC _ _) (Reaches.refl _)))))

theorem t2F (L R : Tape) : steps 4 ⟨L, app (cw 2) R, .F⟩ = some ⟨app [false, false, true, false] L, R, .E⟩ := rfl
theorem t2a (L R : Tape) :
    steps 1 (onL (app [false, false, true, false] L) R .C) = some ⟨app [true, false, true, false] L, R, .E⟩ := rfl
theorem t2b (L R : Tape) :
    steps 3 (onL (app [true, false, true, false] L) R .C) = some ⟨app [false, true, true, false] L, R, .E⟩ := rfl
theorem t2c (L R : Tape) :
    steps 1 (onL (app [false, true, true, false] L) R .C) = some ⟨app [true, true, true, false] L, R, .E⟩ := rfl
theorem t1F (L R : Tape) : steps 4 ⟨L, app (cw 1) R, .F⟩ = some ⟨app [true, true, true, false] L, R, .B⟩ := rfl
theorem tB (d : Nat) (L R : Tape) : steps 1 ⟨L, app (cw d) R, .B⟩ = some (onL L (app (mk d) R) .B) := by
  rcases d with _ | _ | d <;> rfl
theorem tBm (d : Nat) (L R : Tape) : steps 1 ⟨L, app (mk d) R, .B⟩ = some (onL L (app (cw d) R) .C) := by
  rcases d with _ | _ | d <;> rfl
theorem t1B (L R : Tape) :
    steps 4 (onL (app [true, true, true, false] L) R .B) = some (onL L (app (cw 1) R) .C) := rfl

/-- Digit 2: it becomes 0 and the number above gains 4. -/
theorem trip_two (n v : Nat) (R : Tape) (h : v + 4 < 3 ^ n) :
    Trip (app (cw 2) (tnum n v R)) (app (cw 0) (tnum n (v + 4) R)) := fun L =>
  R_of (t2F _ _) ((incE n v _ R (by omega)).trans (R_of (t2a _ _) ((incE n (v + 1) _ R (by omega)).trans
    (R_of (t2b _ _) ((incE n (v + 1 + 1) _ R (by omega)).trans (R_of (t2c _ _)
    ((incE n (v + 1 + 1 + 1) _ R (by omega)).trans (R_of (cC _ _) (Reaches.refl _)))))))))

/-- Digit 1: it becomes h (1, with the next word marked). -/
theorem trip_one (n v : Nat) (R : Tape) :
    Trip (app (cw 1) (tnum (n + 1) v R)) (app (cw 1) (tnumM (n + 1) v R)) := fun _ =>
  R_of (t1F _ _) (R_of (tB _ _ _) (R_of (t1B _ _) (Reaches.refl _)))

/-- Digit h: the mark is taken off and the 1 becomes 0. -/
theorem trip_half (n v : Nat) (R : Tape) :
    Trip (app (cw 1) (tnumM (n + 1) v R)) (app (cw 0) (tnum (n + 1) v R)) := fun _ =>
  R_of (t1F _ _) (R_of (tBm _ _ _) (R_of (cC _ _) (Reaches.refl _)))

/-- The lowest nonzero digit and the number above it, before a trip. -/
def front : Lo → Nat → Nat → Tape → Tape
  | .one, n, v, R => app (cw 1) (tnum n v R)
  | .half, n, v, R => app (cw 1) (tnumM n v R)
  | .two, n, v, R => app (cw 2) (tnum n v R)

/-- ... and after it: 1 → h, h → 0, 2 → 0. -/
def frontAfter : Lo → Nat → Nat → Tape → Tape
  | .one, n, v, R => app (cw 1) (tnumM n v R)
  | .half, n, v, R => app (cw 0) (tnum n v R)
  | .two, n, v, R => app (cw 0) (tnum n v R)

/-- **A trip is an E-send**: behind `a` zero digits, for every number with v + 4 < 3^n. -/
theorem trip_esend (a n v : Nat) (x : Lo) (R : Tape) (h : v + 4 < 3 ^ n) :
    Trip (twl (List.replicate a 1) (front x n v R)) (twl (List.replicate a 1) (frontAfter x n (v + gain x) R)) := by
  apply Trip.ones _ a
  cases n with
  | zero => simp at h
  | succ n =>
    cases x with
    | one => exact trip_one n v R
    | half => exact trip_half n v R
    | two => exact trip_two (n + 1) v R h

end H154101
