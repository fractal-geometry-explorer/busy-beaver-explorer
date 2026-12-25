import Zone

/-!
# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: text is copied into the new zone, letter by letter

Written by `py/fronts.py` of the folder of 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC---, on top of `Zone.lean`
(`Ret`: the head goes into the rest and comes back with a new header).

At the inner edge of the right zone stands a **front**, a short fixed word.  Behind it lies a text in the letters `u` and
`v`, and then anything else.  The front takes the first letter of the text away, the same letter is added to the zone, and
the same front stands behind it (`Copier`).  So a text of any length is laid down unchanged as new zone, for any zone word
before it and anything behind it, as long as what lies behind sends the head back each time it comes: twice for each `u`,
three times for each `v` (`copies`).  Proved for the five fronts `0 u`, `0 u 0 u`, `0 uv 101`, `0 u 0 uv 101` and
`0 u 0 uv 1010 uv 1010 uv 1010 u`.  A sixth front holds one letter and gives it out when it takes the next (`Carrier`,
`carries`): it copies as well, one letter behind.

The twin 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- has the same rules in a mirror.
-/

namespace H112382.Copy

open TM

set_option maxRecDepth 20000

/-- Letters in front of the rest let the head through, both ways. -/
theorem through {n : Nat} {R R' : Tape} (h : Ret n R R') (w : List Bool) :
    Ret (n + 102 * w.length) (zone w R) (zone w R') := by
  intro X
  obtain ⟨k, hk, h2⟩ := inward w (app [true, false, true, false, true] X) R
  rw [recut] at h2
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans h2 (h _)) (outward w X R'))

theorem zone_append (w t : List Bool) (R : Tape) : zone (w ++ t) R = zone w (zone t R) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (app (letIn a)) ih

theorem atEnd_move (a : Bool) (w : List Bool) (R : Tape) : atEnd (w ++ [a]) R = atEnd w (zone [a] R) := by
  unfold atEnd; rw [zone_append]

/-- How often the head goes to what lies behind the text while the text is copied. -/
def cost : List Bool → Nat
  | [] => 0
  | false :: t => cost t + 2
  | true :: t => cost t + 3

theorem cost_cons (a : Bool) (t : List Bool) : cost (a :: t) = cost t + cost [a] := by cases a <;> simp [cost]

/-- The front `g` moves one letter from the text behind it to the zone before it, and is the same front again. -/
def Copier (g : Tape → Tape) : Prop :=
  ∀ (a : Bool) (w : List Bool) (y : Nat → Tape) (n : Nat → Nat),
    (∀ i, i < cost [a] → Ret (n i) (y i) (y (i + 1))) →
    ∃ m, steps m (atEnd w (g (zone [a] (y 0)))) = some (atEnd (w ++ [a]) (g (y (cost [a]))))

/-- The front `C a` holds the letter `a`: it takes the next letter `b` and gives out `a`. -/
def Carrier (C : Bool → Tape → Tape) : Prop :=
  ∀ (a b : Bool) (w : List Bool) (y : Nat → Tape) (n : Nat → Nat),
    (∀ i, i < cost [b] → Ret (n i) (y i) (y (i + 1))) →
    ∃ m, steps m (atEnd w (C a (zone [b] (y 0)))) = some (atEnd (w ++ [a]) (C b (y (cost [b]))))

/-- **Copying.**  The text `t` behind the front becomes new zone, letter by letter and unchanged, for every zone word `w`,
as long as what lies behind the text (`z 0`, then `z 1`, ...) sends the head back each time. -/
theorem copies {g : Tape → Tape} (hg : Copier g) (t w : List Bool) (z : Nat → Tape) (n : Nat → Nat)
    (h : ∀ i, i < cost t → Ret (n i) (z i) (z (i + 1))) :
    ∃ m, steps m (atEnd w (g (zone t (z 0)))) = some (atEnd (w ++ t) (g (z (cost t)))) := by
  induction t generalizing w z n with
  | nil => exact ⟨0, by simp [cost, zone]⟩
  | cons a t ih =>
    have hc := cost_cons a t
    obtain ⟨m1, h1⟩ := hg a w (fun i => zone t (z i)) (fun i => n i + 102 * t.length)
      (fun i hi => through (h i (by omega)) t)
    obtain ⟨m2, h2⟩ := ih (w ++ [a]) (fun i => z (i + cost [a])) (fun i => n (i + cost [a]))
      (fun i hi => by
        have := h (i + cost [a]) (by omega)
        rwa [show i + cost [a] + 1 = i + 1 + cost [a] by omega] at this)
    refine ⟨m1 + m2, ?_⟩
    have e : w ++ a :: t = (w ++ [a]) ++ t := by simp
    rw [e, hc]
    simp only [Nat.zero_add] at h2
    exact steps_seq trans h1 h2

/-- **Copying, one letter behind.**  The front gives out the letter it held and then the text, up to the last letter,
which it holds at the end. -/
theorem carries {C : Bool → Tape → Tape} (hC : Carrier C) (t : List Bool) (a : Bool) (w : List Bool) (z : Nat → Tape)
    (n : Nat → Nat) (h : ∀ i, i < cost t → Ret (n i) (z i) (z (i + 1))) :
    ∃ m u b, a :: t = u ++ [b] ∧
      steps m (atEnd w (C a (zone t (z 0)))) = some (atEnd (w ++ u) (C b (z (cost t)))) := by
  induction t generalizing a w z n with
  | nil => exact ⟨0, [], a, rfl, by simp [cost, zone]⟩
  | cons b t ih =>
    have hc := cost_cons b t
    obtain ⟨m1, h1⟩ := hC a b w (fun i => zone t (z i)) (fun i => n i + 102 * t.length)
      (fun i hi => through (h i (by omega)) t)
    obtain ⟨m2, u, c, e, h2⟩ := ih b (w ++ [a]) (fun i => z (i + cost [b])) (fun i => n (i + cost [b]))
      (fun i hi => by
        have := h (i + cost [b]) (by omega)
        rwa [show i + cost [b] + 1 = i + 1 + cost [b] by omega] at this)
    refine ⟨m1 + m2, a :: u, c, by rw [e]; rfl, ?_⟩
    have e' : w ++ a :: u = (w ++ [a]) ++ u := by simp
    rw [e', hc]
    simp only [Nat.zero_add] at h2
    exact steps_seq trans h1 h2

/-! ## The fronts, visit by visit -/

theorem frontA_u_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y) := by
  intro X
  rfl

theorem frontA_u_2 {n0 n1 : Nat} {y y1 y2 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) :
    Ret (126 + n0 + 148 + n1 + 33) (app [false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y)
      (app [true, false, true, true, false, false, false, true, false, true, true, false, false] y2) := by
  intro X
  have a0 : steps 126 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y)) =
      some (at_ (app foot (app [false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 33 (at_ (app [true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ X (app hdr (app [true, false, true, true, false, false, false, true, false, true, true, false, false] y2))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2)

theorem frontA_v_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y) := by
  intro X
  rfl

theorem frontA_v_2 {n0 n1 : Nat} {y y1 y2 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) :
    Ret (73 + n0 + 148 + n1 + 102) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false] y2) := by
  intro X
  have a0 : steps 73 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y)) =
      some (at_ (app foot (app [false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 102 (at_ (app [false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ X (app hdr (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false] y2))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2)

theorem frontA_v_3 {n0 : Nat} {y y1 : Tape} (h0 : Ret n0 y y1) :
    Ret (124 + n0 + 90) (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, false, true, false, true, true, false, false] y1) := by
  intro X
  have a0 : steps 124 (at_ (app foot X) (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false] y)) =
      some (at_ (app foot (app [true, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 90 (at_ (app [true, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ X (app hdr (app [false, true, false, true, true, false, true, false, true, false, true, true, false, false] y1))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (a0) (h0 _)) a1)

/-- The front `0 u` copies. -/
def frontA (y : Tape) : Tape := app [false, true, false, true, true, false, false] y

theorem frontA_copies : Copier frontA := by
  intro a w y n h
  rw [atEnd_move]
  cases a
  · have v1 := zone_visit (frontA_u_1 (y := y 0)) w
    have v2 := zone_visit (frontA_u_2 (h 0 (by decide)) (h 1 (by decide))) w
    exact ⟨_, steps_seq trans (v1) v2⟩
  · have v1 := zone_visit (frontA_v_1 (y := y 0)) w
    have v2 := zone_visit (frontA_v_2 (h 0 (by decide)) (h 1 (by decide))) w
    have v3 := zone_visit (frontA_v_3 (h 2 (by decide))) w
    exact ⟨_, steps_seq trans (steps_seq trans (v1) v2) v3⟩

theorem frontB_u_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, false, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, true, true, false, false] y) := by
  intro X
  rfl

theorem frontB_u_2 {n0 n1 : Nat} {y y1 y2 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) :
    Ret (321 + n0 + 148 + n1 + 48) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, true, true, false, false] y)
      (app [true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false] y2) := by
  intro X
  have a0 : steps 321 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, true, true, false, false] y)) =
      some (at_ (app foot (app [false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [true, false, true, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 48 (at_ (app [true, false, true, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ X (app hdr (app [true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false] y2))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2)

theorem frontB_v_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true] y) := by
  intro X
  rfl

theorem frontB_v_2 {n0 n1 : Nat} {y y1 y2 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) :
    Ret (268 + n0 + 148 + n1 + 123) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, false] y2) := by
  intro X
  have a0 : steps 268 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true] y)) =
      some (at_ (app foot (app [false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 123 (at_ (app [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ X (app hdr (app [false, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, false] y2))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2)

theorem frontB_v_3 {n0 : Nat} {y y1 : Tape} (h0 : Ret n0 y y1) :
    Ret (227 + n0 + 109) (app [false, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, false] y1) := by
  intro X
  have a0 : steps 227 (at_ (app foot X) (app [false, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, false] y)) =
      some (at_ (app foot (app [true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 109 (at_ (app [true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ X (app hdr (app [false, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, false] y1))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (a0) (h0 _)) a1)

/-- The front `0 u 0 u` copies. -/
def frontB (y : Tape) : Tape := app [false, true, false, true, true, false, false, false, true, false, true, true, false, false] y

theorem frontB_copies : Copier frontB := by
  intro a w y n h
  rw [atEnd_move]
  cases a
  · have v1 := zone_visit (frontB_u_1 (y := y 0)) w
    have v2 := zone_visit (frontB_u_2 (h 0 (by decide)) (h 1 (by decide))) w
    exact ⟨_, steps_seq trans (v1) v2⟩
  · have v1 := zone_visit (frontB_v_1 (y := y 0)) w
    have v2 := zone_visit (frontB_v_2 (h 0 (by decide)) (h 1 (by decide))) w
    have v3 := zone_visit (frontB_v_3 (h 2 (by decide))) w
    exact ⟨_, steps_seq trans (steps_seq trans (v1) v2) v3⟩

theorem frontC_u_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y) := by
  intro X
  rfl

theorem frontC_u_2 {n0 n1 : Nat} {y y1 y2 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) :
    Ret (168 + n0 + 148 + n1 + 303) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y)
      (app [true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y2) := by
  intro X
  have a0 : steps 168 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y)) =
      some (at_ (app foot (app [false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 303 (at_ (app [true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ X (app hdr (app [true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y2))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2)

theorem frontC_v_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y) := by
  intro X
  rfl

theorem frontC_v_2 {n0 n1 n2 : Nat} {y y1 y2 y3 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) (h2 : Ret n2 y2 y3) :
    Ret (115 + n0 + 148 + n1 + 272 + n2 + 121) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false] y3) := by
  intro X
  have a0 : steps 115 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y)) =
      some (at_ (app foot (app [false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 272 (at_ (app [false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ (app foot (app [true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y2) := rfl
  have a3 : steps 121 (at_ (app [true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y3)) =
      some (at_ X (app hdr (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false] y3))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2) (h2 _)) a3)

theorem frontC_v_3 {y : Tape}  :
    Ret (321) (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y) := by
  intro X
  rfl

/-- The front `0 uv 101` copies. -/
def frontC (y : Tape) : Tape := app [false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y

theorem frontC_copies : Copier frontC := by
  intro a w y n h
  rw [atEnd_move]
  cases a
  · have v1 := zone_visit (frontC_u_1 (y := y 0)) w
    have v2 := zone_visit (frontC_u_2 (h 0 (by decide)) (h 1 (by decide))) w
    exact ⟨_, steps_seq trans (v1) v2⟩
  · have v1 := zone_visit (frontC_v_1 (y := y 0)) w
    have v2 := zone_visit (frontC_v_2 (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))) w
    have v3 := zone_visit (frontC_v_3 (y := y 3)) w
    exact ⟨_, steps_seq trans (steps_seq trans (v1) v2) v3⟩

theorem frontD_u_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y) := by
  intro X
  rfl

theorem frontD_u_2 {n0 n1 : Nat} {y y1 y2 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) :
    Ret (363 + n0 + 148 + n1 + 318) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y)
      (app [true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y2) := by
  intro X
  have a0 : steps 363 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y)) =
      some (at_ (app foot (app [false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 318 (at_ (app [true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ X (app hdr (app [true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y2))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2)

theorem frontD_v_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y) := by
  intro X
  rfl

theorem frontD_v_2 {n0 n1 n2 : Nat} {y y1 y2 y3 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) (h2 : Ret n2 y2 y3) :
    Ret (310 + n0 + 148 + n1 + 272 + n2 + 142) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false] y3) := by
  intro X
  have a0 : steps 310 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y)) =
      some (at_ (app foot (app [false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 272 (at_ (app [false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ (app foot (app [true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y2) := rfl
  have a3 : steps 142 (at_ (app [true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y3)) =
      some (at_ X (app hdr (app [false, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false] y3))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2) (h2 _)) a3)

theorem frontD_v_3 {y : Tape}  :
    Ret (443) (app [false, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y) := by
  intro X
  rfl

/-- The front `0 u 0 uv 101` copies. -/
def frontD (y : Tape) : Tape := app [false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y

theorem frontD_copies : Copier frontD := by
  intro a w y n h
  rw [atEnd_move]
  cases a
  · have v1 := zone_visit (frontD_u_1 (y := y 0)) w
    have v2 := zone_visit (frontD_u_2 (h 0 (by decide)) (h 1 (by decide))) w
    exact ⟨_, steps_seq trans (v1) v2⟩
  · have v1 := zone_visit (frontD_v_1 (y := y 0)) w
    have v2 := zone_visit (frontD_v_2 (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))) w
    have v3 := zone_visit (frontD_v_3 (y := y 3)) w
    exact ⟨_, steps_seq trans (steps_seq trans (v1) v2) v3⟩

theorem frontE_u_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, true, true, false, false] y) := by
  intro X
  rfl

theorem frontE_u_2 {n0 n1 : Nat} {y y1 y2 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) :
    Ret (1032 + n0 + 148 + n1 + 903) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, true, true, false, false] y)
      (app [true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false] y2) := by
  intro X
  have a0 : steps 1032 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, true, false, true, true, false, false] y)) =
      some (at_ (app foot (app [false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [true, false, true, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 903 (at_ (app [true, false, true, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ X (app hdr (app [true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false] y2))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2)

theorem frontE_v_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true] y) := by
  intro X
  rfl

theorem frontE_v_2 {n0 n1 n2 : Nat} {y y1 y2 y3 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) (h2 : Ret n2 y2 y3) :
    Ret (979 + n0 + 148 + n1 + 396 + n2 + 1243) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false] y3) := by
  intro X
  have a0 : steps 979 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true] y)) =
      some (at_ (app foot (app [false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 396 (at_ (app [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ (app foot (app [true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X)) y2) := rfl
  have a3 : steps 1243 (at_ (app [true, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true] X) (app hdr y3)) =
      some (at_ X (app hdr (app [false, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false] y3))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2) (h2 _)) a3)

theorem frontE_v_3 {y : Tape}  :
    Ret (443) (app [false, true, false, true, false, true, false, true, true, false, true, false, true, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false] y) := by
  intro X
  rfl

/-- The front `0 u 0 uv 1010 uv 1010 uv 1010 u` copies. -/
def frontE (y : Tape) : Tape := app [false, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, false] y

theorem frontE_copies : Copier frontE := by
  intro a w y n h
  rw [atEnd_move]
  cases a
  · have v1 := zone_visit (frontE_u_1 (y := y 0)) w
    have v2 := zone_visit (frontE_u_2 (h 0 (by decide)) (h 1 (by decide))) w
    exact ⟨_, steps_seq trans (v1) v2⟩
  · have v1 := zone_visit (frontE_v_1 (y := y 0)) w
    have v2 := zone_visit (frontE_v_2 (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))) w
    have v3 := zone_visit (frontE_v_3 (y := y 3)) w
    exact ⟨_, steps_seq trans (steps_seq trans (v1) v2) v3⟩

theorem carry_uu_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y) := by
  intro X
  rfl

theorem carry_uu_2 {n0 n1 : Nat} {y y1 y2 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) :
    Ret (675 + n0 + 148 + n1 + 1146) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y)
      (app [true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y2) := by
  intro X
  have a0 : steps 675 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false] y)) =
      some (at_ (app foot (app [false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 1146 (at_ (app [true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ X (app hdr (app [true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y2))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2)

theorem carry_uv_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y) := by
  intro X
  rfl

theorem carry_uv_2 {n0 n1 n2 : Nat} {y y1 y2 y3 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) (h2 : Ret n2 y2 y3) :
    Ret (622 + n0 + 148 + n1 + 272 + n2 + 964) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y)
      (app [true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false] y3) := by
  intro X
  have a0 : steps 622 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true] y)) =
      some (at_ (app foot (app [false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 272 (at_ (app [false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ (app foot (app [true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y2) := rfl
  have a3 : steps 964 (at_ (app [true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y3)) =
      some (at_ X (app hdr (app [true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false] y3))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2) (h2 _)) a3)

theorem carry_vu_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, true, false, true, true, false, false] y) := by
  intro X
  rfl

theorem carry_vu_2 {n0 n1 : Nat} {y y1 y2 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) :
    Ret (1113 + n0 + 148 + n1 + 1220) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, true, false, true, true, false, false] y)
      (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y2) := by
  intro X
  have a0 : steps 1113 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, true, false, true, true, false, false] y)) =
      some (at_ (app foot (app [false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 1220 (at_ (app [true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ X (app hdr (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y2))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2)

theorem carry_vu_3 {y : Tape}  :
    Ret (321) (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y)
      (app [false, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y) := by
  intro X
  rfl

theorem carry_vv_1 {y : Tape}  :
    Ret (107) (app [false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true] y) := by
  intro X
  rfl

theorem carry_vv_2 {n0 n1 n2 : Nat} {y y1 y2 y3 : Tape} (h0 : Ret n0 y y1) (h1 : Ret n1 y1 y2) (h2 : Ret n2 y2 y3) :
    Ret (1060 + n0 + 148 + n1 + 272 + n2 + 1038) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true] y)
      (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false] y3) := by
  intro X
  have a0 : steps 1060 (at_ (app foot X) (app [false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true] y)) =
      some (at_ (app foot (app [false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y) := rfl
  have a1 : steps 148 (at_ (app [false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y1)) =
      some (at_ (app foot (app [false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y1) := rfl
  have a2 : steps 272 (at_ (app [false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y2)) =
      some (at_ (app foot (app [true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X)) y2) := rfl
  have a3 : steps 1038 (at_ (app [true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, false, true, false, true, false, true, false, false, true, false, true, false, true] X) (app hdr y3)) =
      some (at_ X (app hdr (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false] y3))) := rfl
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans (a0) (h0 _)) a1) (h1 _)) a2) (h2 _)) a3)

theorem carry_vv_3 {y : Tape}  :
    Ret (321) (app [false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false] y)
      (app [false, true, false, true, true, false, true, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false] y) := by
  intro X
  rfl

/-- The front `0 uv 101 v 101 v ...`, in the two forms that hold a letter `u` and a letter `v`. -/
def carry : Bool → Tape → Tape
  | false, y => app [false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true] y
  | true, y => app [false, true, false, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, true, false, true, true, false, true, false, true, false, true, false, true, false, true, true, false, true, true, false, false, false, true, false, true, true, false, false] y

theorem carry_carries : Carrier carry := by
  intro a b w y n h
  rw [atEnd_move]
  cases a <;> cases b
  · have v1 := zone_visit (carry_uu_1 (y := y 0)) w
    have v2 := zone_visit (carry_uu_2 (h 0 (by decide)) (h 1 (by decide))) w
    exact ⟨_, steps_seq trans (v1) v2⟩
  · have v1 := zone_visit (carry_uv_1 (y := y 0)) w
    have v2 := zone_visit (carry_uv_2 (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))) w
    exact ⟨_, steps_seq trans (v1) v2⟩
  · have v1 := zone_visit (carry_vu_1 (y := y 0)) w
    have v2 := zone_visit (carry_vu_2 (h 0 (by decide)) (h 1 (by decide))) w
    have v3 := zone_visit (carry_vu_3 (y := y 2)) w
    exact ⟨_, steps_seq trans (steps_seq trans (v1) v2) v3⟩
  · have v1 := zone_visit (carry_vv_1 (y := y 0)) w
    have v2 := zone_visit (carry_vv_2 (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))) w
    have v3 := zone_visit (carry_vv_3 (y := y 3)) w
    exact ⟨_, steps_seq trans (steps_seq trans (v1) v2) v3⟩

end H112382.Copy
