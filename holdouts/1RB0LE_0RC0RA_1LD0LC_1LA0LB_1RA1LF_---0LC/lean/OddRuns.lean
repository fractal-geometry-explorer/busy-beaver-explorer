import Machine

/-!
# The machine can only halt with nothing but blank tape left of the head

Left of the head the tape is always made of runs of 1s separated by single 0s, and every run between two 0s has odd
length, except possibly the leftmost one.  The run next to the head has a parity fixed by the state (`Inv`):

| state | 1s directly left of the head |
|---|---|
| A, F | even (0 included) |
| B, E | odd |
| C reading 0 | odd, or 0 after a complete run |
| C reading 1 | any |
| D reading 0 | odd |
| D reading 1 | even |

One step keeps this, whatever is right of the head (`inv_step`).  F reads 0 only when it arrives from the last 1 of the
tape, so a halt happens only with blank tape to the left of the head (`halt_at_left_end`).  Between two visits to the
left end the machine cannot halt (`no_halt_inside`, for any tape beyond a stretch `w` of this form).

Kernel only.
-/

namespace H136111

open TM

/-- The tape left of the head, over a tape `Z` that the head has not entered: runs of 1s separated by single 0s, all runs
between two 0s odd.  The parity of the run next to the head is `p` (`true` = odd).  The run that touches `Z` has no
parity condition. -/
inductive Runs (Z : Tape) : Bool → Tape → Prop
  | base (p : Bool) : Runs Z p Z
  | one {p : Bool} {l : Tape} : Runs Z p l → Runs Z (!p) (cons true l)
  | zero {l : Tape} : Runs Z true l → Runs Z false (cons false l)

/-- What holds of the left tape in each state, for the symbol `b` under the head. -/
def Ok (Z : Tape) : St → Bool → Tape → Prop
  | .A, _, l => Runs Z false l
  | .B, _, l => Runs Z true l
  | .C, false, l => Runs Z true l ∨ ∃ l', Runs Z true l' ∧ l = cons false l'
  | .C, true, l => ∃ p, Runs Z p l
  | .D, false, l => Runs Z true l
  | .D, true, l => Runs Z false l
  | .E, _, l => Runs Z true l
  | .F, _, l => Runs Z false l

/-- The invariant; F reads a 0 only when everything left of it is `Z`. -/
def Inv (Z : Tape) (c : Config) : Prop :=
  Ok Z c.st (c.r 0) c.l ∧ (c.st = .F → c.r 0 = false → c.l = Z)

theorem Runs.of_true {Z l : Tape} (h : Runs Z true l) : l = Z ∨ ∃ l', Runs Z false l' ∧ l = cons true l' := by
  generalize hp : true = p at h
  cases h with
  | base => exact .inl rfl
  | @one q l' h' => cases q with
    | false => exact .inr ⟨l', h', rfl⟩
    | true => cases hp
  | zero => cases hp

theorem Runs.of_false {Z l : Tape} (h : Runs Z false l) :
    l = Z ∨ ∃ b l', Runs Z true l' ∧ l = cons b l' := by
  generalize hp : false = p at h
  cases h with
  | base => exact .inl rfl
  | @one q l' h' => cases q with
    | true => exact .inr ⟨true, l', h', rfl⟩
    | false => cases hp
  | @zero l' h' => exact .inr ⟨false, l', h', rfl⟩

theorem Runs.odd {Z l : Tape} (h : Runs Z false l) : Runs Z true (cons true l) := h.one
theorem Runs.even {Z l : Tape} (h : Runs Z true l) : Runs Z false (cons true l) := h.one

/-- One step keeps the invariant, unless the head leaves the stretch and enters `Z` (`c.l = Z` and a move left). -/
theorem inv_step {Z : Tape} {c c' : Config} (h : Inv Z c) (hs : step c = some c') :
    Inv Z c' ∨ (c.l = Z ∧ ∃ w s, trans c.st (c.r 0) = some (w, .L, s)) := by
  obtain ⟨l, r, s⟩ := c
  obtain ⟨h, -⟩ := h
  cases s <;> cases hr : r 0 <;> simp only [Ok, hr] at h <;>
    simp only [step, TM.step, trans, hr, Option.some.injEq, reduceCtorEq] at hs
  case A.false => subst hs; exact .inl ⟨h.odd, by simp⟩
  case A.true =>
    subst hs
    obtain rfl | ⟨b, l', h', rfl⟩ := h.of_false
    · exact .inr ⟨rfl, _, _, congrArg (trans _) hr⟩
    · exact .inl ⟨h', by simp⟩
  case B.false =>
    subst hs
    refine .inl ⟨?_, by simp⟩
    show Ok Z .C (tail r 0) _
    cases tail r 0
    · exact .inr ⟨l, h, rfl⟩
    · exact ⟨false, h.zero⟩
  case B.true => subst hs; exact .inl ⟨h.zero, by simp⟩
  case C.false =>
    subst hs
    obtain h | ⟨l', h', rfl⟩ := h
    · obtain rfl | ⟨l', h', rfl⟩ := h.of_true
      · exact .inr ⟨rfl, _, _, congrArg (trans _) hr⟩
      · exact .inl ⟨h', by simp⟩
    · exact .inl ⟨h', by simp⟩
  case C.true =>
    subst hs
    obtain ⟨p, h⟩ := h
    cases h with
    | base => exact .inr ⟨rfl, _, _, congrArg (trans _) hr⟩
    | one h' => exact .inl ⟨⟨_, h'⟩, by simp⟩
    | zero h' => exact .inl ⟨.inl h', by simp⟩
  case D.false =>
    subst hs
    obtain rfl | ⟨l', h', rfl⟩ := h.of_true
    · exact .inr ⟨rfl, _, _, congrArg (trans _) hr⟩
    · exact .inl ⟨h', by simp⟩
  case D.true =>
    subst hs
    obtain rfl | ⟨b, l', h', rfl⟩ := h.of_false
    · exact .inr ⟨rfl, _, _, congrArg (trans _) hr⟩
    · exact .inl ⟨h', by simp⟩
  case E.false => subst hs; exact .inl ⟨h.even, by simp⟩
  case E.true =>
    subst hs
    obtain rfl | ⟨l', h', rfl⟩ := h.of_true
    · exact .inr ⟨rfl, _, _, congrArg (trans _) hr⟩
    · exact .inl ⟨h', by simp⟩
  case F.true =>
    subst hs
    cases hl : l 0
    · obtain rfl | ⟨b, l', h', rfl⟩ := h.of_false
      · exact .inr ⟨rfl, _, _, congrArg (trans _) hr⟩
      · cases hl; exact .inl ⟨.inl h', by simp⟩
    · obtain rfl | ⟨b, l', h', rfl⟩ := h.of_false
      · exact .inr ⟨rfl, _, _, congrArg (trans _) hr⟩
      · cases hl; exact .inl ⟨⟨_, h'⟩, by simp⟩

/-- On blank tape the head may also enter `Z`: the invariant is kept by every step. -/
theorem inv_step_blank {c c' : Config} (h : Inv blank c) (hs : step c = some c') : Inv blank c' := by
  obtain h' | ⟨hl, w, s, ht⟩ := inv_step h hs
  · exact h'
  · obtain ⟨l, r, q⟩ := c
    dsimp only at hl ht
    subst hl
    simp only [step, TM.step, ht, Option.some.injEq] at hs
    subst hs
    refine ⟨?_, fun _ _ => tail_blank⟩
    show Ok blank s false (tail blank)
    rw [tail_blank]
    cases s <;> first | exact Runs.base _ | exact .inl (Runs.base _)

/-- The invariant holds along the whole run from blank tape. -/
theorem inv_run : ∀ (n : Nat) {c c' : Config}, Inv blank c → steps n c = some c' → Inv blank c'
  | 0, _, _, h, hs => by cases hs; exact h
  | n + 1, c, c', h, hs => by
    cases h1 : step c with
    | none => simp [steps, TM.steps, h1] at hs
    | some d => exact inv_run n (inv_step_blank h h1) (by simpa [steps, TM.steps, h1] using hs)

/-- At every step of the run from blank tape, the tape left of the head is made of runs of 1s separated by single 0s,
all of odd length between two 0s, the leftmost run excepted. -/
theorem inv_from_blank {n : Nat} {c : Config} (h : steps n init = some c) : Inv blank c :=
  inv_run n (c := init) ⟨show Runs blank false blank from .base _, fun h => by cases h⟩ h

/-- **A halt needs blank tape left of the head**: if the run from blank tape reaches a halting configuration, the head
is in state F on a 0 with no 1 to its left. -/
theorem halt_at_left_end {n : Nat} {c : Config} (h : steps n init = some c) (hh : step c = none) :
    c.st = .F ∧ c.r 0 = false ∧ c.l = blank := by
  have hF : c.st = .F ∧ c.r 0 = false := by
    obtain ⟨l, r, s⟩ := c
    cases s <;> cases hr : r 0 <;> simp_all [step, TM.step, trans]
  exact ⟨hF.1, hF.2, (inv_from_blank h).2 hF.1 hF.2⟩

/-- **No halt inside**: from a configuration whose left tape is a stretch of this form in front of any tape `Z`, the
machine halts only after the head has come to the cell next to `Z`. -/
theorem no_halt_inside {Z : Tape} : ∀ (n : Nat) {c : Config}, Inv Z c → steps n c = none →
    ∃ m d, m < n ∧ steps m c = some d ∧ d.l = Z
  | 0, _, _, hs => by cases hs
  | n + 1, c, h, hs => by
    cases h1 : step c with
    | none =>
      refine ⟨0, c, by omega, rfl, ?_⟩
      have hF : c.st = .F ∧ c.r 0 = false := by
        obtain ⟨l, r, s⟩ := c
        cases s <;> cases hr : r 0 <;> simp_all [step, TM.step, trans]
      exact h.2 hF.1 hF.2
    | some d =>
      obtain h' | ⟨hl, -⟩ := inv_step h h1
      · obtain ⟨m, e, hm, he, hz⟩ := no_halt_inside n h' (by simpa [steps, TM.steps, h1] using hs)
        exact ⟨m + 1, e, by omega, by simpa [steps, TM.steps, h1] using he, hz⟩
      · exact ⟨0, c, by omega, rfl, hl⟩

/-- A halt does happen from a run of exactly two 1s at the left end, when the carry arrives there in state D on a 0. -/
theorem halts_from_two (r : Tape) (hr : r 0 = false) :
    ∃ c, steps 3 ⟨app [true, true] blank, r, .D⟩ = some c ∧ step c = none := by
  refine ⟨⟨blank, cons false (cons true (cons false (cons true (tail r)))), .F⟩, ?_, rfl⟩
  simp [steps, TM.steps, TM.step, trans, hr, tail_blank, blank]

end H136111

#print axioms H136111.halt_at_left_end
#print axioms H136111.no_halt_inside
