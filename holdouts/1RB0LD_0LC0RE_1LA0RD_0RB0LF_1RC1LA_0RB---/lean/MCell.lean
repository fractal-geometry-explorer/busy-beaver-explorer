import MTail

/-! # Moving to another event cell: short rules that need no word grammar beyond the first item

Table 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---, the mirror of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- with
states renamed.  Written by hand; kernel only.

An event (`Ev`) allows any tape on the far left and after R, so the run is at an event far more often than the stage
follower lists: about every 11 steps.  Between such events the head often moves to another event cell.  The rules:

* `cell_z1`: Z starts with the digit 1: 8 steps, event cell +4, that digit goes to the left tape.
* `cell_110`: `0 11 0` with an event layout from that last 0 on: 5 steps, event cell +3.
* `cell_z0`, `cell_unit`: Z starts with 0, or Z is empty and the right side takes a unit: the ordinary event at the
  same cell, for any left tape whose visit in D ends in E or F (`LeftOK`; `leftOK_of_linc`: the base-3 words).
* `cell_q1`: Z empty, Q = 1^w, then `01 00` and any tape: event cell -2, Z = 0, Q = 0^w, the rest unchanged.
* `cell_q3`: Z empty, Q = 1 0 1^k, then `01 00`: event cell +1, Z = 0^(k+3) in front of what followed `01 0`.
* `cell_q2`: Z empty, Q = 0 1^k, then `01 00`, for the one left end that comes back in every stage: event cell -27.

`Rule` collects them, and `not_halts_of_open_cells`: this machine never halts if every event of its run at which none
of the rules applies is followed by another event.  `c/mcell.cpp` lists the events of the run where none applies. -/

namespace H55410M

open TM

/-- A left tape whose visit in D ends in E or F. -/
def LeftOK (L : Tape) : Prop := ∃ (r : St) (L' : Tape), EF r ∧ LVis .D L r L'

theorem leftOK_of_linc (BL : Tape) {n : Nat} {us us' : List LU} (h : linc n us = some us') : LeftOK (lenc BL us) := by
  obtain ⟨r, hr, v⟩ := linc_sound BL n us us' h
  exact ⟨r, _, hr, v⟩

/-- The end of an event on such a left tape. -/
theorem left_finish {L : Tape} (h : LeftOK L) : ∃ L', ∀ T, ∃ t, steps t ⟨L, cons false (cons false T), .D⟩ =
    some ⟨cons false L', cons false T, .A⟩ := by
  obtain ⟨r, L', hr, v⟩ := h
  refine ⟨L', fun T => ?_⟩
  obtain ⟨t1, h1⟩ := v false T
  have h2 : steps 2 ⟨cons false L', cons false T, r⟩ = some ⟨cons false L', cons false T, .A⟩ := by
    rcases hr with rfl | rfl <;> rfl
  exact ⟨_, steps_seq trans h1 h2⟩

/-- Every left tape is allowed in an event. -/
theorem ev_any (L B : Tape) (z : List Bool) (its : List Item) (l : Item) :
    Ev ⟨cons false L, cons false (enc zd z (encT B its l)), .A⟩ := ⟨L, B, [.rest], z, its, l, rfl⟩

/-- Another event at least one step later. -/
def Next (c : Config) : Prop := ∃ s c', steps (s + 1) c = some c' ∧ Ev c'

/-! ## Rules at the same cell, and the two short moves to the right -/

theorem cell_z1 (L B : Tape) (z : List Bool) (its : List Item) (l : Item) :
    steps 8 ⟨cons false L, cons false (enc zd (true :: z) (encT B its l)), .A⟩ =
      some ⟨cons false (cons true (cons false (cons true (cons false L)))),
        cons false (enc zd z (encT B its l)), .A⟩ := rfl

theorem cell_110 (L X : Tape) :
    steps 5 ⟨cons false L, cons false (cons true (cons true (cons false X))), .A⟩ =
      some ⟨cons false (cons false (cons true (cons false L))), cons false X, .A⟩ := rfl

theorem cell_z0 {L : Tape} (hL : LeftOK L) (B : Tape) (z : List Bool) (its : List Item) (l : Item) :
    Next ⟨cons false L, cons false (enc zd (false :: z) (encT B its l)), .A⟩ := by
  have h : evNext (false :: z) its l = some (true :: z, its, l) := rfl
  obtain ⟨t1, h1⟩ := event_right (B := B) h L
  obtain ⟨L', hf⟩ := left_finish hL
  obtain ⟨t2, h2⟩ := hf (enc zd (true :: z) (encT B its l))
  cases t1 with
  | zero => cases congrArg TM.Cfg.st (Option.some.inj h1)
  | succ s =>
    refine ⟨s + t2, _, ?_, ev_any L' B (true :: z) its l⟩
    rw [show s + t2 + 1 = (s + 1) + t2 by omega]
    exact steps_seq trans h1 h2

theorem cell_unit {L : Tape} (hL : LeftOK L) {X B : Tape} {its : List Item} {l : Item} (h : UD X (encT B its l)) :
    Next ⟨cons false L, cons false X, .A⟩ := by
  obtain ⟨y1, y2, u1, ub, u2, u3⟩ := h
  have s0 : steps 1 ⟨cons false L, cons false X, .A⟩ = some ⟨cons true (cons false L), X, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := u1 true (cons false L)
  have s1 : steps 1 ⟨cons false L, cons true y1, .E⟩ = some ⟨cons false (cons false L), y1, .F⟩ := rfl
  obtain ⟨t2, c2⟩ := ub false (cons false L)
  have s2 : steps 1 ⟨cons false L, cons false y1, .C⟩ = some ⟨cons false (cons false L), y1, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := u2 false (cons false L)
  have s3 : steps 3 ⟨cons false L, cons false y2, .E⟩ = some ⟨cons true (cons false L), y2, .B⟩ := rfl
  obtain ⟨t4, c4⟩ := u3 true (cons false L)
  have s4 : steps 1 ⟨cons false L, cons true (encT B its l), .C⟩ =
      some ⟨L, cons false (cons false (encT B its l)), .D⟩ := rfl
  obtain ⟨L', hf⟩ := left_finish hL
  obtain ⟨t5, c5⟩ := hf (encT B its l)
  have H := steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3
    (steps_seq trans s3 (steps_seq trans c4 (steps_seq trans s4 c5)))))))
  exact ⟨_, _, steps_congr trans (Nat.add_comm 1 _) (steps_seq trans s0 H), ev_any L' B [] its l⟩

/-! ## The crossings: Z empty, Q near its wrap, then `01 00` -/

/-- `01 00` visited in A: out in E, left as `01 01`. -/
theorem e_A_0100 (T : Tape) : Vis .A (cons false (cons true (cons false (cons false T)))) .E
    (cons false (cons true (cons false (cons true T)))) := by
  intro a L
  exact ⟨9, rfl⟩

/-- The last word's digits, then `01 00 T`. -/
def endT (T : Tape) : Tape := cons false (cons true (cons false (cons false T)))

/-- Digits `0100` read two cells later are digits `0001` of Q. -/
theorem shiftQ (w : Nat) (T : Tape) :
    cons false (cons false (rep w [false, true, false, false] (cons false (cons true T)))) =
      enc qd (List.replicate w false) (cons false (cons false (cons false (cons true T)))) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    show cons false (cons false (cons false (cons true (cons false (cons false
      (rep w [false, true, false, false] (cons false (cons true T)))))))) = _
    rw [ih]; rfl

/-- Digits `0100` read one cell later are digits `0010` of Z. -/
theorem shiftZ (w : Nat) (z : List Bool) {T X : Tape} (h : cons true T = enc zd z X) :
    cons false (rep w [false, true, false, false] (cons false (cons true (cons false (cons true T))))) =
      enc zd (List.replicate (w + 1) false ++ z) X := by
  induction w with
  | zero =>
    show cons false (cons false (cons true (cons false (cons true T)))) =
      cons false (cons false (cons true (cons false (enc zd z X))))
    rw [h]
  | succ w ih =>
    show cons false (cons false (cons true (cons false (cons false
      (rep w [false, true, false, false] (cons false (cons true (cons false (cons true T))))))))) = _
    rw [ih]; rfl

theorem enc_replicate_end (w : Nat) (T : Tape) :
    enc qd (List.replicate w false) (cons false (cons false (cons false (cons true T)))) =
      enc qd (List.replicate (w + 1) false) T := by
  induction w with
  | zero => rfl
  | succ w ih =>
    show app (qd false) (enc qd (List.replicate w false) _) = app (qd false) (enc qd (List.replicate (w + 1) false) T)
    rw [ih]

/-- **Q = 1^w, then `01 00`**: the next event is two cells to the left, with Z = 0, Q = 0^w and the rest unchanged. -/
theorem cell_q1 (w : Nat) {y : Tape} (hy : LeftOK y) (T : Tape) :
    ∃ y' t, steps (t + 1) ⟨cons false (cons true (cons false y)),
        cons false (cons true (cons true (rep w [false, true, false, true] (endT T)))), .A⟩ =
      some ⟨cons false y', cons false (enc zd [false] (encT T [] (List.replicate w false, []))), .A⟩ := by
  obtain ⟨y', hf⟩ := left_finish hy
  have s0 : steps 1 ⟨cons false (cons true (cons false y)),
      cons false (cons true (cons true (rep w [false, true, false, true] (endT T)))), .A⟩ =
      some ⟨cons true (cons false (cons true (cons false y))),
        cons true (cons true (rep w [false, true, false, true] (endT T))), .B⟩ := rfl
  have v : Vis .B (cons true (cons true (rep w [false, true, false, true] (endT T)))) .A
      (crossOut w (cons true (cons false (cons true T)))) := cross_end w (e_A_0100 T)
  obtain ⟨t1, c1⟩ := v true (cons false (cons true (cons false y)))
  generalize hX : crossOut w (cons true (cons false (cons true T))) = X at c1
  have s1 : steps 3 ⟨cons false (cons true (cons false y)), cons true X, .A⟩ =
      some ⟨y, cons false (cons false (cons false (cons false X))), .D⟩ := rfl
  obtain ⟨t2, c2⟩ := hf (cons false (cons false X))
  have e : cons false (cons false X) = enc zd [false] (encT T [] (List.replicate w false, [])) := by
    subst hX
    cases w with
    | zero => rfl
    | succ w =>
      show cons false (cons false (cons true (cons false (cons true (cons true (cons false (cons false
        (rep w [false, true, false, false] (cons false (cons true (cons false (cons true T)))))))))))) =
        cons false (cons false (cons true (cons false (cons true (cons true
          (enc qd (List.replicate (w + 1) false) (cons false (cons true T))))))))
      rw [shiftQ, enc_replicate_end]
  rw [e] at c2 s1
  exact ⟨y', _, steps_congr trans (Nat.add_comm 1 _) (steps_seq trans s0 (steps_seq trans c1
    (steps_seq trans s1 c2)))⟩

/-- Q = 1^(w+1): a visit in A of the last item's words, out in E. -/
theorem qwave_end (w : Nat) (T : Tape) : Vis .A (rep w [false, true, false, true] (endT T)) .E
    (rep w [false, true, false, false] (cons false (cons true (cons false (cons true T))))) :=
  qwave w (e_A_0100 T)

/-- **Q = 1 0 1^k, then `01 00 T`**, with `1 T` in the layout: the next event is one cell to the right, for any left
tape, with k + 3 more digits 0 in front of the Z of `1 T`. -/
theorem cell_q3 (k : Nat) (L : Tape) {T : Tape} {z : List Bool} {X : Tape} (h : cons true T = enc zd z X) :
    ∃ t, steps (t + 1) ⟨cons false L, cons false (cons true (cons true (app [false, true, false, true]
        (app [false, false, false, true] (rep k [false, true, false, true] (endT T)))))), .A⟩ =
      some ⟨cons false (cons true L), cons false (enc zd (List.replicate (k + 3) false ++ z) X), .A⟩ := by
  have v1 : Vis .B (cons true (cons true (app [false, true, false, true]
        (app [false, false, false, true] (rep k [false, true, false, true] (endT T)))))) .E
      (cons false (cons true (rep (k + 2) [false, true, false, true] (endT T)))) :=
    w_b11_B_11_FC_AD_EC_AD_E l_q_F_1 (l_q_A_1d l_q_E_0 l_q_A_0) l_q_E_0 l_q_A_0
  have v2 : Vis .F (cons false (cons true (rep (k + 2) [false, true, false, true] (endT T)))) .C
      (cons false (cons true (rep (k + 2) [false, true, false, true] (endT T)))) := l_c_F
  have v3 : Vis .A (cons false (cons true (rep (k + 2) [false, true, false, true] (endT T)))) .D
      (cons false (cons false (rep (k + 2) [false, true, false, false]
        (cons false (cons true (cons false (cons true T))))))) := cross31 (k + 2) (e_A_0100 T)
  have e := shiftZ (k + 2) z h
  obtain ⟨t1, c1⟩ := v1 true (cons false L)
  obtain ⟨t2, c2⟩ := v2 false (cons false L)
  obtain ⟨t3, c3⟩ := v3 false (cons false L)
  rw [e] at c3
  generalize hY : rep (k + 2) [false, true, false, true] (endT T) = Y at *
  generalize hE : enc zd (List.replicate (k + 2 + 1) false ++ z) X = E at *
  have s0 : steps 1 ⟨cons false L, cons false (cons true (cons true (app [false, true, false, true]
        (app [false, false, false, true] (rep k [false, true, false, true] (endT T)))))), .A⟩ =
      some ⟨cons true (cons false L), cons true (cons true (app [false, true, false, true]
        (app [false, false, false, true] (rep k [false, true, false, true] (endT T))))), .B⟩ := rfl
  have s1 : steps 1 ⟨cons false L, cons true (cons false (cons true Y)), .E⟩ =
      some ⟨cons false (cons false L), cons false (cons true Y), .F⟩ := rfl
  have s2 : steps 1 ⟨cons false L, cons false (cons false (cons true Y)), .C⟩ =
      some ⟨cons false (cons false L), cons false (cons true Y), .A⟩ := rfl
  have s3 : steps 5 ⟨cons false L, cons false (cons false E), .D⟩ =
      some ⟨cons false (cons true L), cons false E, .A⟩ := rfl
  subst hY
  exact ⟨_, steps_congr trans (Nat.add_comm 1 _) (steps_seq trans s0 (steps_seq trans c1 (steps_seq trans s1
    (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3 s3))))))⟩

/-- The left end that comes back in every stage: the 29 cells left of the event cell, nearest first. -/
def stageEnd : List Bool := [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, true, false, true, false, true, false, false]

set_option maxRecDepth 4000 in
/-- **Q = 0 1^k, then `01 00`, on the left end `stageEnd`** (any tape beyond it): the next event is 27 cells to the
left, with Z = 0 and Q = 1 0 0 0 0. -/
theorem cell_q2 (k : Nat) (Y T : Tape) :
    ∃ B t, steps (t + 1) ⟨app stageEnd Y, cons false (cons true (cons true (app [false, false, false, true]
        (rep k [false, true, false, true] (endT T))))), .A⟩ =
      some ⟨cons false (cons true Y), cons false (enc zd [false] (encT B [] ([true, false, false, false, false], []))), .A⟩ := by
  obtain ⟨t1, c1⟩ := hit_a2 k (e_A_0100 T) true (app stageEnd Y)
  generalize cons false (rep (k + 1) [false, true, false, false] (cons false (cons true (cons false (cons true T))))) = R at c1
  have s0 : steps 1 ⟨app stageEnd Y, cons false (cons true (cons true (app [false, false, false, true]
        (rep k [false, true, false, true] (endT T))))), .A⟩ =
      some ⟨cons true (app stageEnd Y), cons true (cons true (app [false, false, false, true]
        (rep k [false, true, false, true] (endT T)))), .B⟩ := rfl
  have s1 : steps 51 ⟨app stageEnd Y, cons true (cons false R), .D⟩ =
      some ⟨cons false (cons true Y), cons false (enc zd [false] (encT R [] ([true, false, false, false, false], []))), .A⟩ := rfl
  exact ⟨R, _, steps_congr trans (Nat.add_comm 1 _) (steps_seq trans s0 (steps_seq trans c1 s1))⟩

/-! ## The condition that is left -/

/-- One of the rules applies to the event `c`. -/
inductive Rule : Config → Prop
  | z1 (L B : Tape) (z : List Bool) (its : List Item) (l : Item) :
      Rule ⟨cons false L, cons false (enc zd (true :: z) (encT B its l)), .A⟩
  | q110 (L B : Tape) (z : List Bool) (its : List Item) (l : Item) :
      Rule ⟨cons false L, cons false (cons true (cons true (cons false (enc zd z (encT B its l))))), .A⟩
  | z0 (L B : Tape) (z : List Bool) (its : List Item) (l : Item) : LeftOK L →
      Rule ⟨cons false L, cons false (enc zd (false :: z) (encT B its l)), .A⟩
  | unit (L X B : Tape) (its : List Item) (l : Item) : LeftOK L → UD X (encT B its l) →
      Rule ⟨cons false L, cons false X, .A⟩
  | q1 (w : Nat) (y T : Tape) : LeftOK y →
      Rule ⟨cons false (cons true (cons false y)),
        cons false (cons true (cons true (rep w [false, true, false, true] (endT T)))), .A⟩
  | q2 (k : Nat) (Y T : Tape) :
      Rule ⟨app stageEnd Y, cons false (cons true (cons true (app [false, false, false, true]
        (rep k [false, true, false, true] (endT T))))), .A⟩
  | q3 (k : Nat) (L T B : Tape) (z : List Bool) (its : List Item) (l : Item) : cons true T = enc zd z (encT B its l) →
      Rule ⟨cons false L, cons false (cons true (cons true (app [false, true, false, true]
        (app [false, false, false, true] (rep k [false, true, false, true] (endT T)))))), .A⟩

/-- After every rule there is another event. -/
theorem Rule.next {c : Config} (h : Rule c) : Next c := by
  cases h with
  | z1 L B z its l => exact ⟨7, _, cell_z1 L B z its l, ev_any _ B z its l⟩
  | q110 L B z its l => exact ⟨4, _, cell_110 L _, ev_any _ B z its l⟩
  | z0 L B z its l hL => exact cell_z0 hL B z its l
  | unit L X B its l hL hu => exact cell_unit hL hu
  | q1 w y T hy =>
    obtain ⟨y', t, ht⟩ := cell_q1 w hy T
    exact ⟨t, _, ht, ev_any y' T [false] [] (List.replicate w false, [])⟩
  | q2 k Y T =>
    obtain ⟨B, t, ht⟩ := cell_q2 k Y T
    exact ⟨t, _, ht, ev_any _ B [false] [] ([true, false, false, false, false], [])⟩
  | q3 k L T B z its l h =>
    obtain ⟨t, ht⟩ := cell_q3 k L h
    exact ⟨t, _, ht, ev_any _ B _ its l⟩

/-- The rules cover every event that the chain law or `UnitEv` covers. -/
theorem rule_of_law {c : Config} (h : LawEv c ∨ UnitEv c) : Rule c := by
  rcases h with ⟨BL, B, n, us, us', z, its, l, r, rfl, hl, hr⟩ | ⟨BL, X, B, n, us, us', its, l, rfl, hl, hu⟩
  · match z with
    | true :: z => exact .z1 _ B z its l
    | false :: z => exact .z0 _ B z its l (leftOK_of_linc BL hl)
    | [] =>
      simp only [evNext, incB] at hr
      cases hu : dU (its.length + 1) its l with
      | none => simp [hu] at hr
      | some x => exact .unit _ _ B x.1 x.2 (leftOK_of_linc BL hl) (dU_sound _ its l x hu)
  · exact .unit _ X B its l (leftOK_of_linc BL hl) hu

/-- What is left of `Crossings`: the events of the run at which none of the rules applies. -/
def OpenCells : Prop :=
  (∃ t c, steps t init = some c ∧ Ev c) ∧
  ∀ (t : Nat) (c : Config), steps t init = some c → Ev c → ¬ Rule c → Next c

theorem crossings_of_open_cells (H : OpenCells) : Crossings := by
  refine ⟨H.1, fun t c ht hc _ _ => ?_⟩
  by_cases h : Rule c
  · exact h.next
  · exact H.2 t c ht hc h

/-- The new condition asks for less than the old one. -/
theorem open_cells_of_crossings (H : Crossings) : OpenCells :=
  ⟨H.1, fun t c ht hc h => H.2 t c ht hc (fun h1 => h (rule_of_law (Or.inl h1))) (fun h2 => h (rule_of_law (Or.inr h2)))⟩

/-- **The reduction, with the changes of cell taken out.**  If every event of the run at which none of the rules
applies is followed by another event, this machine never halts from blank tape. -/
theorem not_halts_of_open_cells (H : OpenCells) : ¬ H55410.HaltsFromBlank :=
  not_halts_of_crossings (crossings_of_open_cells H)

end H55410M
