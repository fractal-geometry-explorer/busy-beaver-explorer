import Endk

/-!
# Carries through the end counter at phase 7 (1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC)

After the collision, carries reach the end as A-sends.  The end is the 3-word counter `pk 3 7` = `1100 1100 1101`,
then a tail of base-3 words (`tw`: 0 = `1000`, 1 = `1001`, 2 = `1011`, lowest first; `twl`), then the row `Rt m`,
whose words are digit 1.  One A-send leaves the counter at phase 7 and runs a one-way transducer through the tail
(`pT`, entry state P; `qT`, state Q), coming back in D:

* P: 1 → 2 stop; 0 → 1 then Q; 2 → 0 then Q;
* Q: 0 → 2 stop; 1 → 0 stop; 2 → 1 stay in Q.

It stops by the first row word.  Region by region: the counter `X0` turns into `X1` on the way in, and back through
`X2`; a Q-word `1011` is marked `0110`, then `0111` while the head looks at the next word, and restored to `1001`
on the way back.

* `carry1`: one carry, for any digit list and any tape after one row word;
* **`carry`**: as an `RB .A` fact with the row `Rt (m + 1)`;
* **`carries_ok`**: `c` carries, counted (`carries`: the tail normalised, trailing digits 1 given back to the row).
* **`chain0` … `chain8`**: from the clean end `pk 3 i` + `Rt m`, at most 4 A-sends reach phase 7 with the tail
  still empty and the row 0 to 5 words longer (`rowTrip`: phases 1, 2, 5 and 8 send the head over the whole row,
  which gains a word per trip). Generated and checked by `py/carry_chains.py`.

Kernel only.
-/

namespace H154101

open TM

/-! ## Words and passes -/

/-- A tail word: digit 0 = `1000`, 1 = `1001` (a row word), 2 = `1011`. -/
def tw : Nat → List Bool
  | 0 => [true, false, false, false]
  | 1 => [true, false, false, true]
  | _ => [true, false, true, true]

/-- The tail `ds` (lowest digit first) in front of `R`. -/
def twl : List Nat → Tape → Tape
  | [], R => R
  | d :: ds, R => app (tw d) (twl ds R)

theorem twl_append (a b : List Nat) (R : Tape) : twl (a ++ b) R = twl a (twl b R) := by
  induction a with
  | nil => rfl
  | cons d a ih => simp only [List.cons_append, twl, ih]

/-- The counter at phase 7, and as the carry leaves it (`X1`) and comes back (`X2`); `r`: reversed (nearest first
on the left). -/
def X0 : List Bool := [true, true, false, false, true, true, false, false, true, true, false, true]
def X1r : List Bool := [false, true, false, true, true, true, false, true, true, true, false, true]
def X2r : List Bool := [true, true, false, true, true, true, false, true, true, true, false, true]
/-- A Q-word marked, and marked while the head looks further. -/
def Mr : List Bool := [false, true, true, false]
def M'r : List Bool := [true, true, true, false]

theorem pk37 : pk 3 7 = X0 := by decide

theorem pA (L R : Tape) : steps 12 ⟨L, app X0 R, .A⟩ = some ⟨app X1r L, R, .E⟩ := rfl
theorem pE1 (L R : Tape) : steps 7 ⟨L, app (tw 1) R, .E⟩ = some (onL L (app (tw 0) R) .C) := rfl
theorem pE0 (L R : Tape) : steps 7 ⟨L, app (tw 0) R, .E⟩ = some (onL L (app (tw 2) R) .C) := rfl
theorem pE2 (L R : Tape) : steps 4 ⟨L, app (tw 2) R, .E⟩ = some ⟨app Mr L, R, .C⟩ := rfl
theorem pX1 (L R : Tape) : steps 1 (onL (app X1r L) R .C) = some ⟨app X2r L, R, .E⟩ := rfl
theorem pX2 (L R : Tape) : steps 12 (onL (app X2r L) R .C) = some (onL L (app X0 R) .D) := rfl
theorem pM (L R : Tape) : steps 1 (onL (app Mr L) R .D) = some ⟨app M'r L, R, .E⟩ := rfl
theorem pRet (L R : Tape) : steps 4 (onL (app M'r L) R .C) = some (onL L (app (tw 1) R) .C) := rfl
theorem pq (d : Nat) (L R : Tape) : steps 1 ⟨L, app (tw d) R, .C⟩ = some (onL L (app (tw d) R) .D) := by
  rcases d with _ | _ | d <;> rfl

theorem R_of {k : Nat} {a b x : Config} (h : steps k a = some b) (h2 : Reaches b x) : Reaches a x :=
  Reaches.trans ⟨k, h⟩ h2

/-! ## The transducer -/

/-- State Q (the stopping row word included: an empty tail stands for the row word 1, which becomes 0). -/
def qT : List Nat → List Nat
  | [] => [0]
  | 0 :: ds => 2 :: ds ++ [1]
  | 1 :: ds => 0 :: ds ++ [1]
  | _ :: ds => 1 :: qT ds

/-- Entry state P. -/
def pT : List Nat → List Nat
  | [] => [2]
  | 1 :: ds => 2 :: ds ++ [1]
  | 0 :: ds => 1 :: qT ds
  | _ :: ds => 0 :: qT ds

/-- State Q: the head enters the next word in C, the word before it marked `0110`; it comes back in C, that word
now `0111`. -/
theorem qrun : ∀ (ds : List Nat) (L R : Tape),
    Reaches ⟨app Mr L, twl ds (app (tw 1) R), .C⟩ (onL (app M'r L) (twl (qT ds) R) .C)
  | [], L, R => R_of (pq 1 _ _) (R_of (pM _ _) (R_of (pE1 _ _) (Reaches.refl _)))
  | 0 :: ds, L, R => by
    show Reaches _ (onL (app M'r L) (twl (2 :: ds ++ [1]) R) .C)
    simp only [twl, twl_append]
    exact R_of (pq 0 _ _) (R_of (pM _ _) (R_of (pE0 _ _) (Reaches.refl _)))
  | 1 :: ds, L, R => by
    show Reaches _ (onL (app M'r L) (twl (0 :: ds ++ [1]) R) .C)
    simp only [twl, twl_append]
    exact R_of (pq 1 _ _) (R_of (pM _ _) (R_of (pE1 _ _) (Reaches.refl _)))
  | (d + 2) :: ds, L, R => by
    show Reaches _ (onL (app M'r L) (twl (1 :: qT ds) R) .C)
    exact R_of (pq (d + 2) _ _) (R_of (pM _ _) (R_of (pE2 _ _)
      ((qrun ds (app M'r L) R).trans (R_of (pRet _ _) (Reaches.refl _)))))

/-- **One carry** from the counter at phase 7 through the tail `ds`, stopping by the row word after it. -/
theorem carry1 : ∀ (ds : List Nat) (L R : Tape),
    Reaches ⟨L, app X0 (twl ds (app (tw 1) R)), .A⟩ (onL L (app X0 (twl (pT ds) R)) .D)
  | [], L, R => R_of (pA _ _) (R_of (pE1 _ _) (R_of (pX1 _ _) (R_of (pE0 _ _) (R_of (pX2 _ _) (Reaches.refl _)))))
  | 1 :: ds, L, R => by
    show Reaches _ (onL L (app X0 (twl (2 :: ds ++ [1]) R)) .D)
    simp only [twl, twl_append]
    exact R_of (pA _ _) (R_of (pE1 _ _) (R_of (pX1 _ _) (R_of (pE0 _ _) (R_of (pX2 _ _) (Reaches.refl _)))))
  | 0 :: ds, L, R => by
    show Reaches _ (onL L (app X0 (twl (1 :: qT ds) R)) .D)
    exact R_of (pA _ _) (R_of (pE0 _ _) (R_of (pX1 _ _) (R_of (pE2 _ _)
      ((qrun ds _ R).trans (R_of (pRet _ _) (R_of (pX2 _ _) (Reaches.refl _)))))))
  | (d + 2) :: ds, L, R => by
    show Reaches _ (onL L (app X0 (twl (0 :: qT ds) R)) .D)
    exact R_of (pA _ _) (R_of (pE2 _ _) ((qrun ds _ R).trans (R_of (pRet _ _) (R_of (pX1 _ _)
      (R_of (pE1 _ _) (R_of (pX2 _ _) (Reaches.refl _)))))))

/-- **A carry at phase 7**, as an A-send: the counter stays at phase 7 and the tail goes through the transducer. -/
theorem carry (ds : List Nat) (m : Nat) :
    RB .A (app (pk 3 7) (twl ds (Rt (m + 1)))) (app (pk 3 7) (twl (pT ds) (Rt m))) := by
  intro L
  rw [pk37]
  obtain ⟨k, hk⟩ := carry1 ds L (Rt m)
  exact ⟨k, .D, Or.inr rfl, hk⟩

/-! ## Counted carries -/

/-- Trailing digits 1 of a tail, given back to the row: (the tail without them, their number). -/
def norm1 : List Nat → List Nat × Nat
  | [] => ([], 0)
  | d :: ds => if (norm1 ds).1 = [] ∧ d = 1 then ([], (norm1 ds).2 + 1) else (d :: (norm1 ds).1, (norm1 ds).2)

theorem twl_norm1 : ∀ (ds : List Nat) (m : Nat), twl ds (Rt m) = twl (norm1 ds).1 (Rt (m + (norm1 ds).2))
  | [], m => rfl
  | d :: ds, m => by
    have ih := twl_norm1 ds m
    simp only [norm1]
    split
    · rename_i h
      obtain ⟨h1, rfl⟩ := h
      simp only [twl]; rw [ih, h1]
      show app row (Rt (m + (norm1 ds).2)) = Rt (m + ((norm1 ds).2 + 1))
      rfl
    · simp only [twl]; rw [ih]

/-- One carry on (tail, row length): `none` if there is no row word left. -/
def cstep : List Nat × Nat → Option (List Nat × Nat)
  | (_, 0) => none
  | (ds, m + 1) => some ((norm1 (pT ds)).1, m + (norm1 (pT ds)).2)

/-- `c` carries. -/
def carries : Nat → List Nat × Nat → Option (List Nat × Nat)
  | 0, s => some s
  | c + 1, s => match cstep s with
    | some s' => carries c s'
    | none => none

theorem cstep_ok (ds : List Nat) (m : Nat) (s' : List Nat × Nat) (h : cstep (ds, m) = some s') :
    RB .A (app (pk 3 7) (twl ds (Rt m))) (app (pk 3 7) (twl s'.1 (Rt s'.2))) := by
  cases m with
  | zero => simp [cstep] at h
  | succ m =>
    simp only [cstep, Option.some.injEq] at h
    subst h
    rw [← twl_norm1]
    exact carry ds m

/-- **`c` carries at phase 7**, counted. -/
theorem carries_ok : ∀ (c : Nat) (ds : List Nat) (m : Nat) (s' : List Nat × Nat), carries c (ds, m) = some s' →
    Sends (List.replicate c .A) (app (pk 3 7) (twl ds (Rt m))) (app (pk 3 7) (twl s'.1 (Rt s'.2)))
  | 0, ds, m, s', h => by
    simp only [carries, Option.some.injEq] at h; subst h; exact .nil _
  | c + 1, ds, m, s', h => by
    simp only [carries] at h
    split at h
    · rename_i s1 h1
      exact .cons (cstep_ok ds m s1 h1) (carries_ok c s1.1 s1.2 s' h)
    · exact absurd h (by simp)

example : carries 3 ([2, 2, 1, 0], 5) = some ([2, 0, 0, 0], 5) := by decide


/-! ## From each phase to phase 7 (clean end: the counter, then the row)

From phases 1, 2, 5 and 8 an A-send makes trips: the head runs in F over the row (`1001` -> `0111`), adds one row
word at the end and comes back in C restoring it. The other phases change the counter only. At most 4 A-sends take
every phase to phase 7 and the tail stays empty: the chains write only row words. Generated by `py/carry_chains.py`. -/

theorem tripF (L R : Tape) : steps 4 ⟨L, app row R, .F⟩ = some ⟨app [true, true, true, false] L, R, .F⟩ := rfl
theorem tripC (L R : Tape) : steps 4 (onL (app [true, true, true, false] L) R .C) = some (onL L (app row R) .C) := rfl
theorem tripE (L : Tape) : steps 9 ⟨L, app [true] blank, .F⟩ = some (onL L (app row (app [true] blank)) .C) := rfl

/-- **A trip**: in F over the whole row, one word added at the end, back in C. -/
theorem rowTrip : ∀ (m : Nat) (L : Tape), Reaches ⟨L, Rt m, .F⟩ (onL L (Rt (m + 1)) .C)
  | 0, L => R_of (tripE L) (Reaches.refl _)
  | m + 1, L => R_of (tripF L (Rt m)) ((rowTrip m _).trans (R_of (tripC _ _) (Reaches.refl _)))

def W0 : List Bool := [true, true, false, false, false, false, false, false, false, true, false, true]
def W1 : List Bool := [true, true, false, false, true, true, false, false, false, false, false, true]
def W2 : List Bool := [true, true, false, true, false, true, false, true, true, true, false, true]
def W3 : List Bool := [true, true, false, false, false, false, false, false, true, true, false, true]
def W4 : List Bool := [true, true, false, true, true, true, false, true, false, true, false, true]
def W5 : List Bool := [true, true, false, false, false, false, false, true, true, true, false, true]

theorem snd0_0 (L R : Tape) : steps 11 ⟨L, app (pk 3 0) R, .A⟩ = some (onL L (app (W0) R) .D) := rfl
theorem snd0 (m : Nat) : RB .A (app (pk 3 0) (Rt m)) (app (W0) (Rt m)) := by
  intro L
  obtain ⟨k, hk⟩ := (R_of (snd0_0 _ _) (Reaches.refl _) : Reaches ⟨L, app (pk 3 0) (Rt m), .A⟩ (onL L (app (W0) (Rt m)) .D))
  exact ⟨k, .D, Or.inr rfl, hk⟩
theorem snd1_0 (L R : Tape) : steps 11 ⟨L, app (W0) R, .A⟩ = some (onL L (app (pk 3 4) R) .D) := rfl
theorem snd1 (m : Nat) : RB .A (app (W0) (Rt m)) (app (pk 3 4) (Rt m)) := by
  intro L
  obtain ⟨k, hk⟩ := (R_of (snd1_0 _ _) (Reaches.refl _) : Reaches ⟨L, app (W0) (Rt m), .A⟩ (onL L (app (pk 3 4) (Rt m)) .D))
  exact ⟨k, .D, Or.inr rfl, hk⟩
theorem snd2_0 (L R : Tape) : steps 19 ⟨L, app (pk 3 4) R, .A⟩ = some (onL L (app (W1) R) .D) := rfl
theorem snd2 (m : Nat) : RB .A (app (pk 3 4) (Rt m)) (app (W1) (Rt m)) := by
  intro L
  obtain ⟨k, hk⟩ := (R_of (snd2_0 _ _) (Reaches.refl _) : Reaches ⟨L, app (pk 3 4) (Rt m), .A⟩ (onL L (app (W1) (Rt m)) .D))
  exact ⟨k, .D, Or.inr rfl, hk⟩
theorem snd3_0 (L R : Tape) : steps 19 ⟨L, app (W1) R, .A⟩ = some (onL L (app (pk 3 7) R) .D) := rfl
theorem snd3 (m : Nat) : RB .A (app (W1) (Rt m)) (app (pk 3 7) (Rt m)) := by
  intro L
  obtain ⟨k, hk⟩ := (R_of (snd3_0 _ _) (Reaches.refl _) : Reaches ⟨L, app (W1) (Rt m), .A⟩ (onL L (app (pk 3 7) (Rt m)) .D))
  exact ⟨k, .D, Or.inr rfl, hk⟩
theorem snd4_0 (L R : Tape) : steps 12 ⟨L, app (pk 3 1) R, .A⟩ = some (⟨app (pk 3 6) L, R, .F⟩) := rfl
theorem snd4_1 (L R : Tape) : steps 7 (onL (app (pk 3 6) L) R .C) = some (⟨app (W2) L, R, .F⟩) := rfl
theorem snd4_2 (L R : Tape) : steps 9 (onL (app (W2) L) R .C) = some (⟨app (pk 3 1) L, R, .F⟩) := rfl
theorem snd4_3 (L R : Tape) : steps 7 (onL (app (pk 3 1) L) R .C) = some (⟨app (pk 3 2) L, R, .F⟩) := rfl
theorem snd4_4 (L R : Tape) : steps 12 (onL (app (pk 3 2) L) R .C) = some (onL L (app (pk 3 7) R) .D) := rfl
theorem snd4 (m : Nat) : RB .A (app (pk 3 1) (Rt m)) (app (pk 3 7) (Rt (m + 4))) := by
  intro L
  obtain ⟨k, hk⟩ := (R_of (snd4_0 _ _) ((rowTrip (m) _).trans (R_of (snd4_1 _ _) ((rowTrip (m + 1) _).trans (R_of (snd4_2 _ _) ((rowTrip (m + 1 + 1) _).trans (R_of (snd4_3 _ _) ((rowTrip (m + 1 + 1 + 1) _).trans (R_of (snd4_4 _ _) (Reaches.refl _))))))))) : Reaches ⟨L, app (pk 3 1) (Rt m), .A⟩ (onL L (app (pk 3 7) (Rt (m + 4))) .D))
  exact ⟨k, .D, Or.inr rfl, hk⟩
theorem snd5_0 (L R : Tape) : steps 14 ⟨L, app (pk 3 2) R, .A⟩ = some (⟨app (pk 3 5) L, R, .F⟩) := rfl
theorem snd5_1 (L R : Tape) : steps 35 (onL (app (pk 3 5) L) R .C) = some (⟨app (pk 3 2) L, R, .F⟩) := rfl
theorem snd5_2 (L R : Tape) : steps 12 (onL (app (pk 3 2) L) R .C) = some (onL L (app (pk 3 7) R) .D) := rfl
theorem snd5 (m : Nat) : RB .A (app (pk 3 2) (Rt m)) (app (pk 3 7) (Rt (m + 2))) := by
  intro L
  obtain ⟨k, hk⟩ := (R_of (snd5_0 _ _) ((rowTrip (m) _).trans (R_of (snd5_1 _ _) ((rowTrip (m + 1) _).trans (R_of (snd5_2 _ _) (Reaches.refl _))))) : Reaches ⟨L, app (pk 3 2) (Rt m), .A⟩ (onL L (app (pk 3 7) (Rt (m + 2))) .D))
  exact ⟨k, .D, Or.inr rfl, hk⟩
theorem snd6_0 (L R : Tape) : steps 11 ⟨L, app (pk 3 3) R, .A⟩ = some (onL L (app (W3) R) .D) := rfl
theorem snd6 (m : Nat) : RB .A (app (pk 3 3) (Rt m)) (app (W3) (Rt m)) := by
  intro L
  obtain ⟨k, hk⟩ := (R_of (snd6_0 _ _) (Reaches.refl _) : Reaches ⟨L, app (pk 3 3) (Rt m), .A⟩ (onL L (app (W3) (Rt m)) .D))
  exact ⟨k, .D, Or.inr rfl, hk⟩
theorem snd7_0 (L R : Tape) : steps 11 ⟨L, app (W3) R, .A⟩ = some (onL L (app (pk 3 7) R) .D) := rfl
theorem snd7 (m : Nat) : RB .A (app (W3) (Rt m)) (app (pk 3 7) (Rt m)) := by
  intro L
  obtain ⟨k, hk⟩ := (R_of (snd7_0 _ _) (Reaches.refl _) : Reaches ⟨L, app (W3) (Rt m), .A⟩ (onL L (app (pk 3 7) (Rt m)) .D))
  exact ⟨k, .D, Or.inr rfl, hk⟩
theorem snd8_0 (L R : Tape) : steps 22 ⟨L, app (pk 3 5) R, .A⟩ = some (⟨app (W4) L, R, .F⟩) := rfl
theorem snd8_1 (L R : Tape) : steps 30 (onL (app (W4) L) R .C) = some (onL L (app (pk 3 1) R) .D) := rfl
theorem snd8 (m : Nat) : RB .A (app (pk 3 5) (Rt m)) (app (pk 3 1) (Rt (m + 1))) := by
  intro L
  obtain ⟨k, hk⟩ := (R_of (snd8_0 _ _) ((rowTrip (m) _).trans (R_of (snd8_1 _ _) (Reaches.refl _))) : Reaches ⟨L, app (pk 3 5) (Rt m), .A⟩ (onL L (app (pk 3 1) (Rt (m + 1))) .D))
  exact ⟨k, .D, Or.inr rfl, hk⟩
theorem snd9_0 (L R : Tape) : steps 11 ⟨L, app (pk 3 6) R, .A⟩ = some (onL L (app (W5) R) .D) := rfl
theorem snd9 (m : Nat) : RB .A (app (pk 3 6) (Rt m)) (app (W5) (Rt m)) := by
  intro L
  obtain ⟨k, hk⟩ := (R_of (snd9_0 _ _) (Reaches.refl _) : Reaches ⟨L, app (pk 3 6) (Rt m), .A⟩ (onL L (app (W5) (Rt m)) .D))
  exact ⟨k, .D, Or.inr rfl, hk⟩
theorem snd10_0 (L R : Tape) : steps 11 ⟨L, app (W5) R, .A⟩ = some (onL L (app (pk 3 1) R) .D) := rfl
theorem snd10 (m : Nat) : RB .A (app (W5) (Rt m)) (app (pk 3 1) (Rt m)) := by
  intro L
  obtain ⟨k, hk⟩ := (R_of (snd10_0 _ _) (Reaches.refl _) : Reaches ⟨L, app (W5) (Rt m), .A⟩ (onL L (app (pk 3 1) (Rt m)) .D))
  exact ⟨k, .D, Or.inr rfl, hk⟩
theorem snd11_0 (L R : Tape) : steps 32 ⟨L, app (pk 3 8) R, .A⟩ = some (⟨app (pk 3 8) L, R, .F⟩) := rfl
theorem snd11_1 (L R : Tape) : steps 20 (onL (app (pk 3 8) L) R .C) = some (onL L (app (pk 3 4) R) .D) := rfl
theorem snd11 (m : Nat) : RB .A (app (pk 3 8) (Rt m)) (app (pk 3 4) (Rt (m + 1))) := by
  intro L
  obtain ⟨k, hk⟩ := (R_of (snd11_0 _ _) ((rowTrip (m) _).trans (R_of (snd11_1 _ _) (Reaches.refl _))) : Reaches ⟨L, app (pk 3 8) (Rt m), .A⟩ (onL L (app (pk 3 4) (Rt (m + 1))) .D))
  exact ⟨k, .D, Or.inr rfl, hk⟩
/-- Phase 0: 4 A-send(s) to phase 7, the row 0 word(s) longer. -/
theorem chain0 (m : Nat) :
    Sends (List.replicate 4 .A) (app (pk 3 0) (Rt m)) (app (pk 3 7) (Rt m)) :=
  .cons (snd0 (m)) (.cons (snd1 (m)) (.cons (snd2 (m)) (.cons (snd3 (m)) (.nil _))))
/-- Phase 1: 1 A-send(s) to phase 7, the row 4 word(s) longer. -/
theorem chain1 (m : Nat) :
    Sends (List.replicate 1 .A) (app (pk 3 1) (Rt m)) (app (pk 3 7) (Rt (m + 4))) :=
  .cons (snd4 (m)) (.nil _)
/-- Phase 2: 1 A-send(s) to phase 7, the row 2 word(s) longer. -/
theorem chain2 (m : Nat) :
    Sends (List.replicate 1 .A) (app (pk 3 2) (Rt m)) (app (pk 3 7) (Rt (m + 2))) :=
  .cons (snd5 (m)) (.nil _)
/-- Phase 3: 2 A-send(s) to phase 7, the row 0 word(s) longer. -/
theorem chain3 (m : Nat) :
    Sends (List.replicate 2 .A) (app (pk 3 3) (Rt m)) (app (pk 3 7) (Rt m)) :=
  .cons (snd6 (m)) (.cons (snd7 (m)) (.nil _))
/-- Phase 4: 2 A-send(s) to phase 7, the row 0 word(s) longer. -/
theorem chain4 (m : Nat) :
    Sends (List.replicate 2 .A) (app (pk 3 4) (Rt m)) (app (pk 3 7) (Rt m)) :=
  .cons (snd2 (m)) (.cons (snd3 (m)) (.nil _))
/-- Phase 5: 2 A-send(s) to phase 7, the row 5 word(s) longer. -/
theorem chain5 (m : Nat) :
    Sends (List.replicate 2 .A) (app (pk 3 5) (Rt m)) (app (pk 3 7) (Rt (m + 5))) :=
  .cons (snd8 (m)) (.cons (snd4 (m + 1)) (.nil _))
/-- Phase 6: 3 A-send(s) to phase 7, the row 4 word(s) longer. -/
theorem chain6 (m : Nat) :
    Sends (List.replicate 3 .A) (app (pk 3 6) (Rt m)) (app (pk 3 7) (Rt (m + 4))) :=
  .cons (snd9 (m)) (.cons (snd10 (m)) (.cons (snd4 (m)) (.nil _)))
/-- Phase 7: 0 A-send(s) to phase 7, the row 0 word(s) longer. -/
theorem chain7 (m : Nat) :
    Sends (List.replicate 0 .A) (app (pk 3 7) (Rt m)) (app (pk 3 7) (Rt m)) :=
  .nil _
/-- Phase 8: 3 A-send(s) to phase 7, the row 1 word(s) longer. -/
theorem chain8 (m : Nat) :
    Sends (List.replicate 3 .A) (app (pk 3 8) (Rt m)) (app (pk 3 7) (Rt (m + 1))) :=
  .cons (snd11 (m)) (.cons (snd2 (m + 1)) (.cons (snd3 (m + 1)) (.nil _)))

end H154101
