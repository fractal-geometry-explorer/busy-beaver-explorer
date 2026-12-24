import Walk
import Absorb

/-! # Every change of stage on a wide chain reaches an event, for 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---

Written by `py/wide_port.py` in the folder of 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---; do not edit by hand.

At a change of stage the C-wave (`cwave`) comes back onto the event cell in state D (phase a = 2 or 3 of the first item)
or A (a = 1).  A step later the head stands on the boundary of the left words, in a start node of the automaton of
`Walk.lean`, which leads to the next event for any left words of digits and separators up to the top.
An item with a phase 2 after the first one ends the wave (`Absorb.lean`); then the event is an ordinary one.
Not covered: a first item whose Q is narrower than the hypotheses say, P of fewer than 3 digits, Z not empty, left words
with a junction cell, and chains with defects. -/

namespace H2327
open TM
set_option linter.unusedSimpArgs false

/-- An event is reached after at least one step. -/
def REp (c : Config) : Prop := ∃ s c', steps (s + 1) c = some c' ∧ Ev c'

theorem REp.of {t : Nat} {c c' : Config} (h : steps t c = some c') (ne : c ≠ c') (H : RE c') : REp c := by
  obtain ⟨s, d, e, v⟩ := H
  cases t with
  | zero => exact absurd (Option.some.inj h) ne
  | succ t => exact ⟨t + s, d, by rw [show t + s + 1 = t + 1 + s by omega]; exact steps_seq trans h e, v⟩

/-- Q of the first item, all ones, in the wave: what is left begins with two zero digits. -/
theorem q_wave {T T' : Tape} (hT : Vis .B (cons true (cons false T)) .A (cons true (cons false T'))) (b : Ph) (w m : Nat) :
    ∃ Y X, Vis .A (rep (w + 2) [false, true, false, true] (app [false, true] (enc pd (pIn b m) T))) .E Y ∧
      cons false (cons false Y) = app [false, false, false, true, false, false, false, true] X := by
  cases b with
  | one =>
    have e := shD1 w m T'
    have h := qwave1 hT (w + 1) (m + 2)
    simp only [pIn, enc, enc_p1, pd] at h ⊢
    exact ⟨_, _, h, e⟩
  | three =>
    have e := shD2 w m T'
    have h := qwave3' hT w m
    simp only [pIn, enc, enc_p1, pd] at h ⊢
    exact ⟨_, _, h, e⟩

/-- One zero digit more, for a first item that is wide enough. -/
theorem q_wave' {T T' : Tape} (hT : Vis .B (cons true (cons false T)) .A (cons true (cons false T'))) (b : Ph) (w m : Nat) (hw : b = .one ∨ 1 ≤ w) :
    ∃ Y' X, Vis .A (rep (w + 2) [false, true, false, true] (app [false, true] (enc pd (pIn b m) T))) .E
      (cons false (cons true Y')) ∧ Y' = app [false, false, false, true, false, false, false, true] X := by
  cases b with
  | one =>
    have e := shD1 w m T'
    have h := qwave1 hT (w + 1) (m + 2)
    simp only [pIn, enc, enc_p1, pd] at h ⊢
    refine ⟨_, rep w [false, false, false, true] (app [false, true, true, false] (rep (m + 2) [false, false, true, false] T')), h, ?_⟩
    exact congrArg (fun t => TM.tail (TM.tail (TM.tail (TM.tail t)))) e
  | three =>
    obtain ⟨w, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by cases hw with | inl h => cases h | inr h => omega⟩
    have e := shD2 (w + 1) m T'
    have h := qwave3' hT (w + 1) m
    simp only [pIn, enc, enc_p1, pd] at h ⊢
    refine ⟨_, rep w [false, false, false, true] (app [false, true, true, false, false, false, true, false, true, false, true, false] (rep (m + 1) [false, false, true, false] T')), h, ?_⟩
    exact congrArg (fun t => TM.tail (TM.tail (TM.tail (TM.tail t)))) e

section
variable {T T' : Tape} (hT : Vis .B (cons true (cons false T)) .A (cons true (cons false T')))
  {us : List LU} (g : Good us) (BL : Tape)
include hT g

/-- **Phase a = 1.** -/
theorem stage_1 (b : Ph) (w m : Nat) (hw : b = .one ∨ 1 ≤ w) :
    REp ⟨cons false (lenc BL us), cons false (inItem .one b w m T), .A⟩ := by
  obtain ⟨Y', X, hQ, e⟩ := q_wave' hT b w m hw
  have h : Vis .B (inItem .one b w m T) .A (app [true, false, true, true] Y') := by
    simp only [inItem, qIn, enc_q1]
    exact item_a1 (Y := cons false (cons true (rep (w + 1) [false, true, false, true] _))) hQ
  obtain ⟨t, c⟩ := h true (cons false (lenc BL us))
  have s0 : steps 1 ⟨cons false (lenc BL us), cons false (inItem .one b w m T), .A⟩ =
      some ⟨cons true (cons false (lenc BL us)), inItem .one b w m T, .B⟩ := rfl
  refine REp.of (steps_seq trans s0 c) (fun e => Bool.noConfusion (congrFun (congrArg TM.Cfg.r e) 0)) ?_
  subst e
  exact walk_A g BL _

/-- **Phase a = 3.** -/
theorem stage_3 (b : Ph) (w m : Nat) :
    REp ⟨cons false (lenc BL us), cons false (inItem .three b w m T), .A⟩ := by
  obtain ⟨Y, X, hQ, e⟩ := q_wave hT b w m
  have v1 : Vis .B (inItem .three b w m T) .E (app [false, true, false, true, false, true, false, true, false, true]
      (rep w [false, true, false, true] (app [false, true] (enc pd (pIn b m) T)))) := by
    simp only [inItem, qIn, enc, enc_q1, qd]
    exact item_a3_first
  have v3 := item_a3_wave hQ
  have s0 : steps 1 ⟨cons false (lenc BL us), cons false (inItem .three b w m T), .A⟩ =
      some ⟨cons true (cons false (lenc BL us)), inItem .three b w m T, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := v1 true (cons false (lenc BL us))
  have s1 : steps 1 ⟨cons false (lenc BL us), cons true (app [false, true, false, true, false, true, false, true, false, true]
      (rep w [false, true, false, true] (app [false, true] (enc pd (pIn b m) T)))), .E⟩ = some ⟨cons false (cons false (lenc BL us)), _, .E⟩ := rfl
  have v2 : Vis .E (app [false, true, false, true, false, true, false, true, false, true]
      (rep w [false, true, false, true] (app [false, true] (enc pd (pIn b m) T)))) .C _ := v_E_01_none
  obtain ⟨t2, c2⟩ := v2 false (cons false (lenc BL us))
  have s2 : steps 1 ⟨cons false (lenc BL us), cons false (app [false, true, false, true, false, true, false, true, false, true]
      (rep w [false, true, false, true] (app [false, true] (enc pd (pIn b m) T)))), .C⟩ = some ⟨cons false (cons false (lenc BL us)), _, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := v3 false (cons false (lenc BL us))
  refine REp.of (steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 c3))))) (fun e => by cases congrArg TM.Cfg.st e) ?_
  rw [e]
  exact walk_D3 g BL _

/-- **Phase a = 2.** -/
theorem stage_2 (b : Ph) (w m : Nat) :
    REp ⟨cons false (lenc BL us), cons false (itemX .two (ofPh b) w m T), .A⟩ := by
  obtain ⟨Y, X, hQ, e⟩ := q_wave hT b w m
  have h : Vis .B (itemX .two (ofPh b) w m T) .D (cons false (cons false Y)) := by
    cases b <;> simp only [itemX, ofPh, qx, pxs, pIn, enc, enc_q1, enc_p1, qd, pd] at hQ ⊢ <;> exact w_item_a2 v_E_00_none v_A_00_none v_E_01_none hQ
  have s0 : steps 1 ⟨cons false (lenc BL us), cons false (itemX .two (ofPh b) w m T), .A⟩ =
      some ⟨cons true (cons false (lenc BL us)), itemX .two (ofPh b) w m T, .B⟩ := rfl
  obtain ⟨t, c⟩ := h true (cons false (lenc BL us))
  refine REp.of (steps_seq trans s0 c) (fun e => by cases congrArg TM.Cfg.st e) ?_
  rw [e]
  exact walk_D2 g BL _
end

/-- **Every change of stage on a wide chain reaches an event**, for any left words, any number of items after the first
and any phases, except a first item with b = 2 when no later item has a phase 2 (`change_absorbed` says what happens
then).  Q has `w + 2` digits and P `m + 3`; the first item needs the width `hw`, unless a later item has a phase 2. -/
theorem stage_wide (BL : Tape) {us : List LU} (g : Good us) (x : XItem) (xs : List XItem)
    (h : hasTwo xs = true ∨ x.b ≠ .two) (hw : hasTwo xs = false → 1 ≤ x.w) :
    REp ⟨cons false (lenc BL us), cons false (itemX x.a x.b x.w x.m (chainX xs)), .A⟩ := by
  by_cases h2 : hasTwo xs = true
  · obtain ⟨n, us', hl, _, _⟩ := linc_total _ us g rfl
    obtain ⟨t, c⟩ := change_absorbed_event BL hl (z := []) rfl x xs h2
    exact ⟨t, _, c, _, _, _, _, _, _, rfl⟩
  · have h3 : hasTwo xs = false := by simpa using h2
    have hT := wave_noTwo xs h3
    have hb := h.resolve_left h2
    have hw := hw h3
    obtain ⟨a, b, w, m⟩ := x
    simp only at hb hw ⊢
    cases b with
    | two => exact absurd rfl hb
    | one => cases a with
      | one => exact stage_1 hT g BL .one w m (by first | exact Or.inl rfl | omega)
      | two => exact stage_2 hT g BL .one w m
      | three => exact stage_3 hT g BL .one w m
    | three => cases a with
      | one => exact stage_1 hT g BL .three w m (by first | exact Or.inr hw | omega)
      | two => exact stage_2 hT g BL .three w m
      | three => exact stage_3 hT g BL .three w m

#print axioms stage_wide

end H2327
