import Machine

/-!
# Every second cell: a parity that only the left edge can change

Hand-written.  Fix a cell x and give every cell its height, the distance to the right of x.  Let the head start on x in
state A or E, on a 0.  As long as it does not go left of x (`Above`), every 0 left of the head has even height, and
the head moves right into the states A, C, E exactly at even heights and into B, D, F at odd ones
(`right_state`, `from_edge`).  Nothing is assumed about the cells on the right of x.
So the state in which the head leaves a stretch of tape to the right depends only on the parity of the distance from the last
cell where it turned at the left edge: D (an ordinary answer) at an odd one, E (a new sweep) at an even one.
-/

namespace H60438

open TM

/-- The states entered at the heights of the zeros when the head moves right. -/
def even : St → Bool
  | .A | .C | .E => true
  | _ => false

/-- `Above m c m' c'`: from c at height m the machine comes to c' at height m' and never goes below height 0. -/
inductive Above : Nat → Config → Nat → Config → Prop
  | refl (m : Nat) (c : Config) : Above m c m c
  | right {m m' : Nat} {c c' : Config} {w : Bool} {q : St} :
      Above m c m' c' → trans c'.st (c'.r 0) = some (w, .R, q) → Above m c (m' + 1) ⟨cons w c'.l, tail c'.r, q⟩
  | left {m m' : Nat} {c c' : Config} {w : Bool} {q : St} :
      Above m c (m' + 1) c' → trans c'.st (c'.r 0) = some (w, .L, q) →
      Above m c m' ⟨tail c'.l, cons (c'.l 0) (cons w (tail c'.r)), q⟩

/-- Zeros left of the head stand at even heights; the height fits the state, unless A or E runs left over ones. -/
structure Inv (m : Nat) (c : Config) : Prop where
  zeros : ∀ i, i < m → c.l i = false → (m - 1 - i) % 2 = 0
  head : ((c.st = .A ∨ c.st = .E) ∧ c.r 0 = true) ∨ (m % 2 = 0 ↔ even c.st = true)

theorem inv_right {m : Nat} {c : Config} {w : Bool} {q : St} (h : Inv m c)
    (ht : trans c.st (c.r 0) = some (w, .R, q)) :
    ((m + 1) % 2 = 0 ↔ even q = true) ∧ Inv (m + 1) ⟨cons w c.l, tail c.r, q⟩ := by
  obtain ⟨l, r, st⟩ := c
  obtain ⟨hz, hh⟩ := h
  simp only at hz hh ht
  have key : ((m + 1) % 2 = 0 ↔ even q = true) ∧ (w = false → m % 2 = 0) := by
    cases st <;> cases hr : r 0 <;> simp [hr, trans] at ht hh <;> obtain ⟨rfl, rfl⟩ := ht <;>
      simp [even] at hh ⊢ <;> omega
  refine ⟨key.1, ⟨?_, Or.inr key.1⟩⟩
  intro i hi h0
  match i with
  | 0 => have := key.2 h0; omega
  | i + 1 => have := hz i (by omega) h0; omega

theorem inv_left {m : Nat} {c : Config} {w : Bool} {q : St} (h : Inv (m + 1) c)
    (ht : trans c.st (c.r 0) = some (w, .L, q)) :
    Inv m ⟨tail c.l, cons (c.l 0) (cons w (tail c.r)), q⟩ := by
  obtain ⟨l, r, st⟩ := c
  obtain ⟨hz, hh⟩ := h
  simp only at hz hh ht
  refine ⟨?_, ?_⟩
  · intro i hi h0
    have := hz (i + 1) (by omega) h0
    omega
  · have hq : q = .A ∨ q = .E := by
      cases st <;> cases hr : r 0 <;> simp [hr, trans] at ht <;> simp [← ht.2]
    cases h0 : l 0
    · right
      have := hz 0 (by omega) h0
      have hm : m % 2 = 0 := by omega
      rcases hq with rfl | rfl <;> simp [even, hm]
    · left
      exact ⟨hq, h0⟩

theorem inv_above {m m' : Nat} {c c' : Config} (h : Above m c m' c') (hi : Inv m c) : Inv m' c' := by
  induction h with
  | refl => exact hi
  | right _ ht ih => exact (inv_right (ih hi) ht).2
  | left _ ht ih => exact inv_left (ih hi) ht

/-- Moving right into height m + 1, the machine is in A, C or E if m + 1 is even, and in B, D or F if it is odd. -/
theorem right_state {m0 m : Nat} {c0 c : Config} {w : Bool} {q : St} (hi : Inv m0 c0) (h : Above m0 c0 m c)
    (ht : trans c.st (c.r 0) = some (w, .R, q)) : (m + 1) % 2 = 0 ↔ even q = true :=
  (inv_right (inv_above h hi) ht).1

/-- The start at the left edge: state A or E on a 0, whatever is on either side. -/
theorem inv_edge (L R : Tape) (q : St) (hq : q = .A ∨ q = .E) : Inv 0 ⟨L, cons false R, q⟩ :=
  ⟨fun _ h => absurd h (by omega), Or.inr (by rcases hq with rfl | rfl <;> simp [even])⟩

/-- From the left edge on, the state at a move to the right is fixed by the parity of the distance from that edge. -/
theorem from_edge (L R : Tape) (q0 : St) (hq : q0 = .A ∨ q0 = .E) {m : Nat} {c : Config} {w : Bool} {q : St}
    (h : Above 0 ⟨L, cons false R, q0⟩ m c) (ht : trans c.st (c.r 0) = some (w, .R, q)) :
    (m + 1) % 2 = 0 ↔ even q = true :=
  right_state (inv_edge L R q0 hq) h ht

/-- An ordinary answer (D) at an odd distance only, a new sweep (E) at an even one only. -/
theorem answer_or_sweep (L R : Tape) (q0 : St) (hq : q0 = .A ∨ q0 = .E) {m : Nat} {c : Config} {w : Bool} {q : St}
    (h : Above 0 ⟨L, cons false R, q0⟩ m c) (ht : trans c.st (c.r 0) = some (w, .R, q)) :
    (q = .D → (m + 1) % 2 = 1) ∧ (q = .E → (m + 1) % 2 = 0) := by
  have := from_edge L R q0 hq h ht
  constructor <;> rintro rfl <;> simp [even] at this <;> omega

/-- The tape is blank left of height 0, and height 0 is where the head last read a blank cell at the left edge. -/
structure EdgeRow (m : Nat) (c : Config) : Prop where
  inv : Inv m c
  blank : ∀ i, m ≤ i → c.l i = false

theorem height_step {m : Nat} {c c' : Config} (h : EdgeRow m c) (hs : step c = some c') : ∃ m', EdgeRow m' c' := by
  cases ht : trans c.st (c.r 0) with
  | none => simp [step, TM.step, ht] at hs
  | some x =>
    obtain ⟨w, d, q⟩ := x
    cases d with
    | R =>
      simp only [step, TM.step, ht, Option.some.injEq] at hs
      subst hs
      refine ⟨m + 1, (inv_right h.inv ht).2, ?_⟩
      intro i hi
      match i with
      | i + 1 => exact h.blank i (by omega)
    | L =>
      simp only [step, TM.step, ht, Option.some.injEq] at hs
      subst hs
      match m, h with
      | m + 1, h => exact ⟨m, inv_left h.inv ht, fun i hi => h.blank (i + 1) (by omega)⟩
      | 0, h =>
        have hq : q = .A ∨ q = .E := by
          obtain ⟨l, r, st⟩ := c
          simp only at ht
          cases st <;> cases hr : r 0 <;> simp [hr, trans] at ht <;> simp [← ht.2]
        have h0 : c.l 0 = false := h.blank 0 (Nat.le_refl 0)
        rw [h0]
        exact ⟨0, inv_edge _ _ q hq, fun i _ => h.blank (i + 1) (by omega)⟩

theorem height_steps : ∀ (n m : Nat) (c c' : Config), EdgeRow m c → steps n c = some c' → ∃ m', EdgeRow m' c'
  | 0, m, c, c', h, hs => by simp only [steps, TM.steps, Option.some.injEq] at hs; subst hs; exact ⟨m, h⟩
  | n + 1, m, c, c', h, hs => by
    cases h1 : step c with
    | none => simp [steps, TM.steps, show TM.step trans c = none from h1] at hs
    | some c1 =>
      obtain ⟨m1, h2⟩ := height_step h h1
      exact height_steps n m1 c1 c' h2 (by simpa [steps, TM.steps, show TM.step trans c = some c1 from h1] using hs)

/-- The whole run from blank tape: at every step there is a height m, the distance from the leftmost cell, with zeros
left of the head only at even heights and with the state fixed by the parity of m, unless A or E runs left over ones. -/
theorem run_row (n : Nat) (c : Config) (h : steps n ⟨TM.blank, TM.blank, .A⟩ = some c) : ∃ m, EdgeRow m c :=
  height_steps n 0 _ c ⟨⟨fun _ h => absurd h (by omega), Or.inr (by simp [even])⟩, fun _ _ => rfl⟩ h

end H60438

#print axioms H60438.answer_or_sweep
#print axioms H60438.run_row
