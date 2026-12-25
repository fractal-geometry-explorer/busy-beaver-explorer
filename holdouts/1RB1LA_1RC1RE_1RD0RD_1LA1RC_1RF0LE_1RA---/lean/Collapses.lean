import Return

/-!
# A collapse is survived at least until the second visit to the left edge

Hand-written.  Between a return to the blank right end and the next visit to the left edge, every 0 right of the head at an odd height is
followed by a 0 (`OddOK`).  At the visit all heights grow by one, so no 01 stands at an even height, and by `no_halt_front` there is no
halt before the visit after it (`first_visit_safe`).  `long_sweep_safe`: once the head stands in E
at the edge in front of ten zeros and a tape without 01 at even heights, it does not halt during the next four visits and the long sweep after them.
-/

namespace H60438

open TM

/-- Right of the head (height m) a 0 at an odd height is followed by a 0; in E on a 1 at an odd height the next cell is 0. -/
structure OddOK (m : Nat) (c : Config) : Prop where
  zeros : ∀ k, (m + k) % 2 = 1 → 0 < k → c.r k = false → c.r (k + 1) = false
  here : m % 2 = 1 → c.r 0 = false → c.r 1 = false
  head : c.st = .E → m % 2 = 1 → c.r 1 = false

theorem odd_right {m : Nat} {c : Config} {w : Bool} {q : St} (hi : Inv m c) (h : OddOK m c)
    (ht : trans c.st (c.r 0) = some (w, .R, q)) : OddOK (m + 1) ⟨cons w c.l, tail c.r, q⟩ := by
  refine ⟨fun k hk _ h0 => h.zeros (k + 1) (by omega) (by omega) h0, fun hm h0 => h.zeros 1 (by omega) (by omega) h0, ?_⟩
  intro hq hm
  have := (inv_right hi ht).1
  simp only at hq
  subst hq
  simp [even] at this; omega

theorem odd_left {m : Nat} {c : Config} {w : Bool} {q : St} (hi : Inv (m + 1) c) (h : OddOK (m + 1) c)
    (ht : trans c.st (c.r 0) = some (w, .L, q)) :
    OddOK m ⟨tail c.l, cons (c.l 0) (cons w (tail c.r)), q⟩ := by
  obtain ⟨l, r, st⟩ := c
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3 ht
  have hw : w = false → st = .E := by
    cases st <;> cases hr : r 0 <;> simp [hr, trans] at ht <;> simp [← ht.1]
  have hE : q = .E → w = false := by
    cases st <;> cases hr : r 0 <;> simp [hr, trans] at ht <;> simp [← ht.1, ← ht.2]
  refine ⟨?_, ?_, ?_⟩
  · intro k hk hk0 h0
    match k with
    | 1 => exact h3 (hw h0) (by omega)
    | k + 2 => exact h1 (k + 1) (by omega) (by omega) h0
  · intro hm h0
    have := hi.zeros 0 (by omega) h0
    omega
  · intro hq _
    exact hE hq

theorem odd_above {m m' : Nat} {c c' : Config} (h : Above m c m' c') (hi : Inv m c) (ho : OddOK m c) : OddOK m' c' := by
  induction h with
  | refl => exact ho
  | right ha ht ih => exact odd_right (inv_above ha hi) (ih hi ho) ht
  | left ha ht ih => exact odd_left (inv_above ha hi) (ih hi ho) ht

/-- The configuration one step after the head leaves height 0 to the left. -/
def past (d : Config) (w : Bool) (q : St) : Config := ⟨tail d.l, cons (d.l 0) (cons w (tail d.r)), q⟩

theorem past_no01 {d : Config} {w : Bool} {q : St} (ho : OddOK 0 d)
    (ht : trans d.st (d.r 0) = some (w, .L, q)) : (q = .E → w = false) ∧ (w = false → No01 (past d w q).r) ∧
    ∀ k, (past d w q).r (2 * k + 2) = false → (past d w q).r (2 * k + 3) = false := by
  refine ⟨?_, ?_, ?_⟩
  · cases hs : d.st <;> cases hr : d.r 0 <;> simp [hs, hr, trans] at ht <;> simp [← ht.1, ← ht.2]
  · intro hw k
    match k with
    | 0 => intro _; exact hw
    | k + 1 => exact ho.zeros (2 * k + 1) (by omega) (by omega)
  · intro k
    exact ho.zeros (2 * k + 1) (by omega) (by omega)

/-- No 01 at even heights after the visit: no halt before the next one.  In state A the first two steps are taken by hand. -/
theorem past_safe {d : Config} {w : Bool} {q : St} (ho : OddOK 0 d) (hb : ∀ i, d.l i = false)
    (ht : trans d.st (d.r 0) = some (w, .L, q)) (k : Nat) (e : Config) (h : steps k (past d w q) = some e) (hh : step e = none) :
    ∃ m c a j, a ≤ 2 ∧ steps a (past d w q) = some c ∧ a + j < k ∧ Visit m c j := by
  obtain ⟨h1, h2, h3⟩ := past_no01 ho ht
  have hw : w = false ∨ (w = true ∧ q = .A) := by
    cases hs : d.st <;> cases hr : d.r 0 <;> simp [hs, hr, trans] at ht <;> simp [← ht.1, ← ht.2]
  rcases hw with hw | ⟨hw, hq⟩
  · have hq : q = .A ∨ q = .C ∨ q = .E := by
      cases hs : d.st <;> cases hr : d.r 0 <;> simp [hs, hr, trans] at ht <;> simp [← ht.2]
    have hg : Good 0 (past d w q) := by
      refine ⟨2, .floor 2 _ (by omega), fun n => no01_safe n _ (h2 hw) _ ?_⟩
      rcases hq with rfl | rfl | rfl <;> simp [past, evens, num]
    obtain ⟨j, hj, hv⟩ := halt_after_visit hg h hh
    exact ⟨0, _, 0, j, by omega, rfl, by omega, hv⟩
  · subst hw; subst hq
    have e2 : steps 2 (past d true .A) = some ⟨cons true (cons true (tail d.l)), tail d.r, .E⟩ := by
      simp [steps, TM.steps, TM.step, past, trans, hb 0]
    have hg : Good 2 (⟨cons true (cons true (tail d.l)), tail d.r, .E⟩ : Config) := by
      refine ⟨3, .push true (.push true (.floor 2 _ (by omega)) rfl) rfl, fun n => no01_safe n _ (fun k => h3 k) _ (by simp [evens, num])⟩
    have hk : ∃ k', k = 2 + k' := by
      match k, h with
      | 0, h => simp only [steps, TM.steps, Option.some.injEq] at h; subst h
                simp [step, TM.step, past, trans, hb 0] at hh
      | 1, h => simp [steps, TM.steps, TM.step, past, trans, hb 0] at h; subst h
                simp [step, TM.step, trans] at hh
      | k + 2, _ => exact ⟨k, by omega⟩
    obtain ⟨k', rfl⟩ := hk
    have h' : steps k' _ = some e := steps_add_split trans 2 k' e2 h
    obtain ⟨j, hj, hv⟩ := halt_after_visit hg h' hh
    exact ⟨2, _, 2, j, by omega, e2, by omega, hv⟩

/-- A visit of the run from blank tape after a return to the blank right end: what is known of the tape there. -/
theorem visit_after_return (q : St) (n : Nat) (c : Config) (h : steps n (blankCfg q) = some c) (hr : c.r = TM.blank) :
    ∃ m, (∀ k e, steps k c = some e → step e = none → ∃ j, j < k ∧ Visit m c j) ∧
      ∀ d, Above m c 0 d → OddOK 0 d ∧ (∀ i, d.l i = false) := by
  obtain ⟨m0, h0⟩ := row_blank q
  obtain ⟨m, hm⟩ := height_steps n m0 _ c h0 h
  obtain ⟨i, hl, _, _⟩ := left_of_zeros m c.l hm.inv.zeros
  have hg : Good m c := by
    refine ⟨i, hl, ?_⟩
    rw [hr]
    exact blank_safe _ (by have := num_lt c.st; have := left_lt hl; omega)
  refine ⟨m, fun k e h1 h2 => halt_after_visit hg h1 h2, fun d hd => ⟨odd_above hd hm.inv ?_, ?_⟩⟩
  · constructor <;> intros <;> rw [hr] <;> rfl
  · have key : ∀ {m m' : Nat} {c c' : Config}, Above m c m' c' → (∀ i, m ≤ i → c.l i = false) → ∀ i, m' ≤ i → c'.l i = false := by
      intro m m' c c' h
      induction h with
      | refl => exact id
      | right _ _ ih =>
        intro hb i hi
        match i with
        | i + 1 => exact ih hb i (by omega)
      | left _ _ ih => exact fun hb i hi => ih hb (i + 1) (by omega)
    exact fun i => key hd hm.blank i (by omega)

/-- **Every collapse is survived until the second visit to the left edge.**  After a return to the blank right end a halt needs a first
visit (after j steps) and then, after at most two more steps, a second one. -/
theorem first_visit_safe (q : St) (n : Nat) (c : Config) (h : steps n (blankCfg q) = some c) (hr : c.r = TM.blank)
    (k : Nat) (e : Config) (he : steps k c = some e) (hh : step e = none) :
    ∃ m j d w q1, steps j c = some d ∧ Above m c 0 d ∧ trans d.st (d.r 0) = some (w, .L, q1) ∧
      steps (j + 1) c = some (past d w q1) ∧
      ∃ m' c' a j', a ≤ 2 ∧ steps a (past d w q1) = some c' ∧ j + 1 + a + j' < k ∧ Visit m' c' j' := by
  obtain ⟨m, hv, ho⟩ := visit_after_return q n c h hr
  obtain ⟨j, hj, d, w, q1, ha, hs, ht⟩ := hv k e he hh
  obtain ⟨o1, o2⟩ := ho d ha
  have hp : steps (j + 1) c = some (past d w q1) :=
    steps_seq trans hs (by simp [TM.steps, TM.step, ht, past])
  obtain ⟨k', rfl⟩ : ∃ k', k = j + 1 + k' := ⟨k - (j + 1), by omega⟩
  obtain ⟨m', c', a, j', h1, h2, h3, h4⟩ := past_safe o1 o2 ht k' e (steps_add_split trans (j + 1) k' hp he) hh
  exact ⟨m, j, d, w, q1, hs, ha, ht, hp, m', c', a, j', h1, h2, by omega, h4⟩

/-- **The long sweep of a collapse does not halt.**  The head stands in E on the edge cell with blank tape on its left and ten zeros from the
edge cell on, and the tape has no 01 at even heights.  Then 58 steps later it stands in E on a new edge cell (four visits later), and from there
no halt comes before the next visit. -/
theorem long_sweep_safe (R : Tape) (hN : No01 (app [false, false, false, false, false, false, false, false, false, false] R)) :
    ∃ c, steps 58 ⟨TM.blank, app [false, false, false, false, false, false, false, false, false, false] R, .E⟩ = some c ∧
      c = ⟨TM.blank, app [false, false, false, false, true, true, true, true, true, true, true, true, true, true] R, .E⟩ ∧
      ∀ k e, steps k c = some e → step e = none → ∃ j, j < k ∧ Visit 0 c j := by
  refine ⟨_, rfl, rfl, fun k e h1 hh => halt_after_visit (m := 0) ⟨2, .floor 2 _ (by omega), fun n => ?_⟩ h1 hh⟩
  refine no01_safe n _ ?_ _ (by simp [evens, num])
  intro k
  match k with
  | 0 | 1 => exact fun _ => rfl
  | 2 | 3 | 4 | 5 | 6 => exact fun h => Bool.noConfusion h
  | k + 7 => exact hN (k + 5)

end H60438

#print axioms H60438.first_visit_safe
#print axioms H60438.long_sweep_safe
