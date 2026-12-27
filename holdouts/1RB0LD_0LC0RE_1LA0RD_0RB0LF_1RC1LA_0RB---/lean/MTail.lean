import MReturn
import StageReduction

/-! # The chain law in front of a tail that takes the carries out of R

Table 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---, the mirror of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- with
states renamed.  Written by hand; kernel only.

`chain_event` (`MStage.lean`) holds for any tape B after the last word R, as long as no carry leaves R.  Here carries
may leave R: B is the first of a list of tapes `U 0, U 1, ..., U N`, where a carry (a visit in E or in B) takes each
to the next and comes back out in A (`PS`).  Then the event is the chain law with the i-th carry out of R taking
`U i` to `U (i+1)` (`dUt`, `tail_event`), and it ends in an event of the stage layout again, since an event allows any
tape after R.  This covers Z empty, which is what every change of stage of the run has (`return_event` of
`MReturn.lean` needs Z not empty).

`not_halts_of_crossings`: this machine never halts if every event of its run at which neither the chain law nor a unit
into the whole right side (`UnitEv`; the law with a tail is a case, `unitEv_of_tail`) applies is followed by another
event.  `py/mtail.py` lists what is left in the run. -/

namespace H55410M

open TM

/-- The i-th carry into the tail, while there are fewer than `N`. -/
def kT (N i : Nat) : Option Nat := if i < N then some (i + 1) else none

/-- A unit into the chain when the tail takes up to `N` carries, `i` of them already taken (`n` bounds the recursion):
the new items, the new last item and the number of carries taken. -/
def dUt (N : Nat) : Nat → List Item → Item → Nat → Option (List Item × Item × Nat)
  | 0, _, _, _ => none
  | _ + 1, [], l, i => match qUnit (kT N) l.1 l.2 i with
    | none => none
    | some x => some ([], (x.1, x.2.1), x.2.2)
  | n + 1, j :: rest, l, i => match qUnit (fun s : List Item × Item × Nat => dUt N n s.1 s.2.1 s.2.2) j.1 j.2 (rest, l, i) with
    | none => none
    | some x => some ((x.1, x.2.1) :: x.2.2.1, x.2.2.2.1, x.2.2.2.2)

theorem dUt_sound {N : Nat} {U : Nat → Tape} (hU : ∀ i, i < N → PS (U i) (U (i + 1))) :
    ∀ (n : Nat) (its : List Item) (l : Item) (i : Nat) (r : List Item × Item × Nat), dUt N n its l i = some r →
    UD (encT (U i) its l) (encT (U r.2.2) r.1 r.2.1) := by
  intro n
  induction n with
  | zero => intro its l i r h; simp [dUt] at h
  | succ n ih =>
    intro its l i r h
    cases its with
    | nil =>
      simp only [dUt] at h
      cases hu : qUnit (kT N) l.1 l.2 i with
      | none => simp [hu] at h
      | some x =>
        simp only [hu, Option.some.injEq] at h
        subst h
        refine qUnit_sound (kT N) U ?_ hu
        intro s s' e
        unfold kT at e
        split at e
        · rename_i hs
          simp only [Option.some.injEq] at e
          subst e
          exact hU s hs
        · cases e
    | cons j rest =>
      simp only [dUt] at h
      cases hu : qUnit (fun s : List Item × Item × Nat => dUt N n s.1 s.2.1 s.2.2) j.1 j.2 (rest, l, i) with
      | none => simp [hu] at h
      | some x =>
        simp only [hu, Option.some.injEq] at h
        subst h
        exact qUnit_sound (fun s : List Item × Item × Nat => dUt N n s.1 s.2.1 s.2.2)
          (fun s : List Item × Item × Nat => cons true (cons false (encT (U s.2.2) s.1 s.2.1)))
          (fun s s' e => a_ps (ih s.1 s.2.1 s.2.2 s' e)) hu

/-- An event with Z empty whose right side `X` takes a unit: the left words get one increment, `X` becomes `X'`. -/
theorem ud_event (BL : Tape) {n : Nat} {us us' : List LU} (hl : linc n us = some us') {X X' : Tape} (h : UD X X') :
    ∃ t, steps (t + 1) ⟨cons false (lenc BL us), cons false X, .A⟩ =
      some ⟨cons false (lenc BL us'), cons false X', .A⟩ := by
  generalize hL : lenc BL us = L
  obtain ⟨y1, y2, u1, ub, u2, u3⟩ := h
  have s0 : steps 1 ⟨cons false L, cons false X, .A⟩ = some ⟨cons true (cons false L), X, .B⟩ := rfl
  obtain ⟨t1, c1⟩ := u1 true (cons false L)
  have s1 : steps 1 ⟨cons false L, cons true y1, .E⟩ = some ⟨cons false (cons false L), y1, .F⟩ := rfl
  obtain ⟨t2, c2⟩ := ub false (cons false L)
  have s2 : steps 1 ⟨cons false L, cons false y1, .C⟩ = some ⟨cons false (cons false L), y1, .A⟩ := rfl
  obtain ⟨t3, c3⟩ := u2 false (cons false L)
  have s3 : steps 3 ⟨cons false L, cons false y2, .E⟩ = some ⟨cons true (cons false L), y2, .B⟩ := rfl
  obtain ⟨t4, c4⟩ := u3 true (cons false L)
  have s4 : steps 1 ⟨cons false L, cons true X', .C⟩ = some ⟨L, cons false (cons false X'), .D⟩ := rfl
  obtain ⟨t5, c5⟩ := left_end BL hl X'
  rw [hL] at c5
  have H := steps_seq trans c1 (steps_seq trans s1 (steps_seq trans c2 (steps_seq trans s2 (steps_seq trans c3
    (steps_seq trans s3 (steps_seq trans c4 (steps_seq trans s4 c5)))))))
  exact ⟨_, steps_congr trans (Nat.add_comm 1 _) (steps_seq trans s0 H)⟩

/-- **The chain law with a tail that takes the carries out of R** (Z empty). -/
theorem tail_event (BL : Tape) {n : Nat} {us us' : List LU} (hl : linc n us = some us') {N : Nat} {U : Nat → Tape}
    (hU : ∀ i, i < N → PS (U i) (U (i + 1))) {its : List Item} {l : Item} {r : List Item × Item × Nat}
    (h : dUt N (its.length + 1) its l 0 = some r) :
    ∃ t, steps (t + 1) ⟨cons false (lenc BL us), cons false (encT (U 0) its l), .A⟩ =
      some ⟨cons false (lenc BL us'), cons false (encT (U r.2.2) r.1 r.2.1), .A⟩ :=
  ud_event BL hl (dUt_sound hU _ its l 0 r h)

/-- The chain law applies to the configuration `c`. -/
def LawEv (c : Config) : Prop :=
  ∃ (BL B : Tape) (n : Nat) (us us' : List LU) (z : List Bool) (its : List Item) (l : Item)
    (r : List Bool × List Item × Item), c = ⟨cons false (lenc BL us), cons false (enc zd z (encT B its l)), .A⟩ ∧
    linc n us = some us' ∧ evNext z its l = some r

/-- The whole right side of the configuration `c` (Z empty) takes a unit (`UD`) and is a chain again after it. -/
def UnitEv (c : Config) : Prop :=
  ∃ (BL X B : Tape) (n : Nat) (us us' : List LU) (its : List Item) (l : Item),
    c = ⟨cons false (lenc BL us), cons false X, .A⟩ ∧ linc n us = some us' ∧ UD X (encT B its l)

/-- The chain law with a tail that takes the carries is a case of `UnitEv`. -/
theorem unitEv_of_tail (BL : Tape) {n : Nat} {us us' : List LU} (hl : linc n us = some us') {N : Nat}
    {U : Nat → Tape} (hU : ∀ i, i < N → PS (U i) (U (i + 1))) {its : List Item} {l : Item}
    {r : List Item × Item × Nat} (h : dUt N (its.length + 1) its l 0 = some r) :
    UnitEv ⟨cons false (lenc BL us), cons false (encT (U 0) its l), .A⟩ :=
  ⟨BL, _, U r.2.2, n, us, us', r.1, r.2.1, rfl, hl, dUt_sound hU _ its l 0 r h⟩

/-- What is left of `StageChanges`: only the events of the run at which neither the chain law nor a unit into the
whole right side applies. -/
def Crossings : Prop :=
  (∃ t c, steps t init = some c ∧ Ev c) ∧
  ∀ (t : Nat) (c : Config), steps t init = some c → Ev c → ¬ LawEv c → ¬ UnitEv c →
    ∃ s c', steps (s + 1) c = some c' ∧ Ev c'

theorem stage_changes_of_crossings (H : Crossings) : StageChanges := by
  refine ⟨H.1, fun t BL B us z its l ht _ => ?_⟩
  by_cases h1 : LawEv ⟨cons false (lenc BL us), cons false (enc zd z (encT B its l)), .A⟩
  · obtain ⟨BL1, B1, n, us1, us', z1, its1, l1, r, e, hl, hr⟩ := h1
    obtain ⟨s, hs⟩ := chain_event_pos BL1 B1 hl hr
    rw [e]
    exact ⟨s, _, hs, BL1, B1, us', r.1, r.2.1, r.2.2, rfl⟩
  · by_cases h2 : UnitEv ⟨cons false (lenc BL us), cons false (enc zd z (encT B its l)), .A⟩
    · obtain ⟨BL1, X, B1, n, us1, us', its1, l1, e, hl, hu⟩ := h2
      obtain ⟨s, hs⟩ := ud_event BL1 hl hu
      rw [e]
      exact ⟨s, _, hs, BL1, B1, us', [], its1, l1, rfl⟩
    · exact H.2 t _ ht ⟨BL, B, us, z, its, l, rfl⟩ h1 h2

/-- **The reduction, with the returns taken out.**  If every event of the run at which neither the chain law nor a
unit into the whole right side (`UnitEv`, of which the law with a tail is a case) applies is followed by another event, this machine never halts from blank tape. -/
theorem not_halts_of_crossings (H : Crossings) : ¬ H55410.HaltsFromBlank :=
  not_halts_of_stage_changes (stage_changes_of_crossings H)

end H55410M
