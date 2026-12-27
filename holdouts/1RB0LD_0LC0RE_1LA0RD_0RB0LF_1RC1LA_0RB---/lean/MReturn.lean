import MCross
import MStage

/-! # A return with the D1 before an item's 11, as one event of the layer law

Table 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---, the mirror of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- with
states renamed.

The return (the event at which a carry leaves R) is the layer law of `MLayers.lean` on the items left of the place
where D reads 1, with what lies right of that place acting as one more stream that takes a single carry: the block
`10` in front of an item with phase a = 2, visited in E or in B, comes back out in A with the same tape either way
(`hit_a2_10E`, `hit_a2_10B` of `MCross.lean`), i.e. it adds one to the chain as a P carry would (`PS`).  So the
carry law with the chain ending in such a tail (`dUx`, `evNextX`) gives the whole right half of the return
(`return_vis`): items left of the hit are changed by the ordinary law (the drop law of the notes), the hit item and
everything right of it as `hit_a2` and the crossings say.  The tail is used at most once: a second carry into it is
outside the law (`none`). -/

namespace H55410M

open TM

section
variable (T0 T1 : Tape)

/-- Items `11 [Q] 01 [P] 10`, then the tail: `T0` before the carry into it, `T1` after. -/
def encX : List Item → Bool → Tape
  | [], true => T0
  | [], false => T1
  | i :: rest, b =>
    cons true (cons true (enc qd i.1 (cons false (cons true (enc pd i.2 (cons true (cons false (encX rest b))))))))

/-- A unit into the chain of items in front of the tail (`b`: the tail has not yet taken its carry). -/
def dUx : Nat → List Item → Bool → Option (List Item × Bool)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | n + 1, i :: rest, b =>
    match qUnit (fun s : List Item × Bool => match s with
        | ([], true) => some ([], false)
        | ([], false) => none
        | (j :: r, c) => dUx n (j :: r) c) i.1 i.2 (rest, b) with
    | none => none
    | some x => some ((x.1, x.2.1) :: x.2.2.1, x.2.2.2)

/-- The next Z and chain of a return (`none`: outside the law). -/
def evNextX (z : List Bool) (its : List Item) : Option (List Bool × List Item × Bool) :=
  match (incB z).2 with
  | false => some ((incB z).1, its, true)
  | true => match dUx (its.length + 1) its true with
    | none => none
    | some r => some ((incB z).1, r.1, r.2)

variable {T0 T1}

theorem dUx_sound (hT : PS (cons true (cons false T0)) (cons true (cons false T1))) :
    ∀ (n : Nat) (its : List Item) (b : Bool) (r : List Item × Bool), dUx n its b = some r →
    UD (encX T0 T1 its b) (encX T0 T1 r.1 r.2) := by
  intro n
  induction n with
  | zero => intro its b r h; simp [dUx] at h
  | succ n ih =>
    intro its b r h
    cases its with
    | nil => simp [dUx] at h
    | cons i rest =>
      simp only [dUx] at h
      split at h
      · simp at h
      · rename_i x hu
        simp only [Option.some.injEq] at h
        subst h
        refine qUnit_sound _ (fun s : List Item × Bool => cons true (cons false (encX T0 T1 s.1 s.2))) ?_ hu
        intro s s' e
        match s, e with
        | ([], true), e =>
          simp only [Option.some.injEq] at e; subst e; exact hT
        | ([], false), e => simp at e
        | (j :: r, c), e => exact a_ps (ih (j :: r) c s' e)

/-- **The right half of an event with a tail that takes one carry**, for every layout of the items left of it. -/
theorem event_visX (hT : PS (cons true (cons false T0)) (cons true (cons false T1))) {z : List Bool}
    {its : List Item} {r : List Bool × List Item × Bool} (hz : z ≠ []) (h : evNextX z its = some r) :
    Vis .A (cons false (enc zd z (encX T0 T1 its true))) .D (cons false (enc zd r.1 (encX T0 T1 r.2.1 r.2.2))) := by
  unfold evNextX at h
  cases hc : (incB z).2 with
  | false =>
    simp only [hc, Option.some.injEq] at h
    subst h
    exact l_e (z_inc z hz (fun e => by rw [hc] at e; cases e) (fun _ => rfl))
  | true =>
    simp only [hc] at h
    cases hu : dUx (its.length + 1) its true with
    | none => simp [hu] at h
    | some x =>
      simp only [hu, Option.some.injEq] at h
      subst h
      exact l_e (z_inc z hz (fun _ => dUx_sound hT _ its true x hu) (fun e => by rw [hc] at e; cases e))

end

/-- The tail at a D1 before an item's 11: the item `11 [0 1^k] 01 S`, where `01 S` visited in A comes back in E. -/
theorem tail_a2 (k : Nat) {S S' : Tape} (hA : Vis .A (cons false (cons true S)) .E S') :
    PS (cons true (cons false (cons true (cons true (app [false, false, false, true] (rep k [false, true, false, true] (cons false (cons true S))))))))
      (cons true (cons false (cons true (cons false (rep (k + 1) [false, true, false, false] S'))))) :=
  ⟨hit_a2_10E k hA, hit_a2_10B k hA⟩

/-- **A return whose D1 is before the 11 of a middle item with phases (2, 1)**: items `its` (ordinary law), then the
item `11 [0 1^k] 01 [1^m] 10`, then any items crossed in B → A (`hY`, e.g. `cross_run` up to a short end). -/
theorem return_vis_a2 (k m : Nat) {Y Y' : Tape} (hY : Vis .B Y .A Y') {z : List Bool} {its : List Item}
    {r : List Bool × List Item × Bool} (hz : z ≠ [])
    (h : evNextX z its = some r) :
    Vis .A (cons false (enc zd z (encX (cons true (cons true (app [false, false, false, true] (rep k [false, true, false, true]
        (cons false (cons true (rep m [true, false, true, false] (cons true (cons false Y)))))))))
      (cons true (cons false (rep (k + 1) [false, true, false, false] (cons false (cons true (tailOut m Y')))))) its true)))
      .D (cons false (enc zd r.1 (encX (cons true (cons true (app [false, false, false, true] (rep k [false, true, false, true]
        (cons false (cons true (rep m [true, false, true, false] (cons true (cons false Y)))))))))
      (cons true (cons false (rep (k + 1) [false, true, false, false] (cons false (cons true (tailOut m Y'))))))
      r.2.1 r.2.2))) :=
  event_visX (tail_a2 k (mid_tail m hY)) hz h

/-- **A return whose D1 is before the 11 of the last item**, with Q = 0 1^k and R = 1, then blank cells. -/
theorem return_vis_a2_R1 (k : Nat) (x : Tape) {z : List Bool} {its : List Item}
    {r : List Bool × List Item × Bool} (hz : z ≠ []) (h : evNextX z its = some r) :
    Vis .A (cons false (enc zd z (encX (cons true (cons true (app [false, false, false, true] (rep k [false, true, false, true]
        (app [false, true, true, false, true, false, false, false, false, false] x)))))
      (cons true (cons false (rep (k + 1) [false, true, false, false]
        (app [false, true, false, true, true, false, true, false, false, false] x)))) its true)))
      .D (cons false (enc zd r.1 (encX (cons true (cons true (app [false, false, false, true] (rep k [false, true, false, true]
        (app [false, true, true, false, true, false, false, false, false, false] x)))))
      (cons true (cons false (rep (k + 1) [false, true, false, false]
        (app [false, true, false, true, true, false, true, false, false, false] x)))) r.2.1 r.2.2))) :=
  event_visX (tail_a2 k (S := app [true, false, true, false, false, false, false, false] x) e_A_R1) hz h

/-! ## The D1 at an item's 01 (phase b = 2): the item takes its unit as usual, one increment ending in the hit -/

/-- An increment of Q that wraps (Q all ones), when the block 01 after it, visited in A, comes back in D (instead of
the ordinary A → C, A → D of `l_c_A`, `l_c_A0`): out in D, Q all zeros. -/
theorem q_inc_hit (q : List Bool) (hq : q ≠ []) (hc : (incB q).2 = true) {X X' : Tape}
    (hX : Vis .A (cons false (cons true X)) .D (cons false (cons true X'))) :
    Vis .A (enc qd q (cons false (cons true X))) .D (enc qd (incB q).1 (cons false (cons true X'))) := by
  induction q with
  | nil => exact absurd rfl hq
  | cons b w ih =>
    cases b with
    | false => simp [incB] at hc
    | true =>
      cases w with
      | nil => exact l_q_A_1d (q_bounce [] X) hX
      | cons c w => exact l_q_A_1d (q_bounce _ X) (ih (List.cons_ne_nil c w) hc)

theorem ne_nil_of_incB {q : List Bool} (hq : q ≠ []) : (incB q).1 ≠ [] := by
  intro e; apply hq; apply List.length_eq_zero_iff.mp; rw [← incB_length q, e]; rfl

/-- No wrap: the ordinary increment. -/
theorem q_inc0 (q : List Bool) (hq : q ≠ []) (hc : (incB q).2 = false) (X : Tape) :
    Vis .A (enc qd q (cons false (cons true X))) .D (enc qd (incB q).1 (cons false (cons true X))) :=
  (q_inc q (X := X) (X' := X) (fun e => by rw [hc] at e; cases e) (fun _ => rfl)).1 hq

/-- **A unit into an item whose Q wraps at its `i`-th increment** (i = 1, 2, 3: the phase a), when its block 01,
visited in A at the wrap, comes back in D: the unit is taken as usual (`UD`). -/
theorem ud_hit (q : List Bool) (hq : q ≠ []) {X X' : Tape}
    (hX : Vis .A (cons false (cons true X)) .D (cons false (cons true X'))) :
    ((incB q).2 = true → (incB (incB q).1).2 = false → (incB (incB (incB q).1).1).2 = false →
      UD (cons true (cons true (enc qd q (cons false (cons true X)))))
        (cons true (cons true (enc qd (incB (incB (incB q).1).1).1 (cons false (cons true X')))))) ∧
    ((incB q).2 = false → (incB (incB q).1).2 = true → (incB (incB (incB q).1).1).2 = false →
      UD (cons true (cons true (enc qd q (cons false (cons true X)))))
        (cons true (cons true (enc qd (incB (incB (incB q).1).1).1 (cons false (cons true X')))))) ∧
    ((incB q).2 = false → (incB (incB q).1).2 = false → (incB (incB (incB q).1).1).2 = true →
      UD (cons true (cons true (enc qd q (cons false (cons true X)))))
        (cons true (cons true (enc qd (incB (incB (incB q).1).1).1 (cons false (cons true X')))))) := by
  have h1 := ne_nil_of_incB hq
  have h2 := ne_nil_of_incB h1
  refine ⟨fun c1 c2 c3 => ?_, fun c1 c2 c3 => ?_, fun c1 c2 c3 => ?_⟩
  · exact ud_d (q_bounce_F _ _) (q_inc_hit q hq c1 hX) (q_bounce _ _) (q_inc0 _ h1 c2 _) (q_bounce _ _) (q_inc0 _ h2 c3 _)
  · exact ud_d (q_bounce_F _ _) (q_inc0 q hq c1 _) (q_bounce _ _) (q_inc_hit _ h1 c2 hX) (q_bounce _ _) (q_inc0 _ h2 c3 _)
  · exact ud_d (q_bounce_F _ _) (q_inc0 q hq c1 _) (q_bounce _ _) (q_inc0 _ h1 c2 _) (q_bounce _ _) (q_inc_hit _ h2 c3 hX)

/-- The tail at a D1 at the 01 of a middle item with phase b = 2: the item `11 [Q] 01 [0 1^m] 10 Y`, Q wrapping at
one of the unit's three increments, the items after it crossed B → A. -/
theorem tail_b2 (q : List Bool) (hq : q ≠ []) (m : Nat) {Y Y' : Tape} (hY : Vis .B Y .A Y')
    (hw : ((incB q).2 = true ∧ (incB (incB q).1).2 = false ∧ (incB (incB (incB q).1).1).2 = false) ∨
      ((incB q).2 = false ∧ (incB (incB q).1).2 = true ∧ (incB (incB (incB q).1).1).2 = false) ∨
      ((incB q).2 = false ∧ (incB (incB q).1).2 = false ∧ (incB (incB (incB q).1).1).2 = true)) :
    PS (cons true (cons false (cons true (cons true (enc qd q (cons false (cons true
        (app [true, false, false, false] (rep m [true, false, true, false] (cons true (cons false Y)))))))))))
      (cons true (cons false (cons true (cons true (enc qd (incB (incB (incB q).1).1).1 (cons false (cons true
        (rep (m + 1) [false, false, true, false] (cons false (cons false Y')))))))))) := by
  have u := ud_hit q hq (hit_b2 m hY)
  rcases hw with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · exact a_ps (u.1 c1 c2 c3)
  · exact a_ps (u.2.1 c1 c2 c3)
  · exact a_ps (u.2.2 c1 c2 c3)

/-- **A return whose D1 is at the 01 of a middle item with phase b = 2**: items `its` (ordinary law), then that
item, then items crossed B → A (`hY`). -/
theorem return_vis_b2 (q : List Bool) (hq : q ≠ []) (m : Nat) {Y Y' : Tape} (hY : Vis .B Y .A Y')
    (hw : ((incB q).2 = true ∧ (incB (incB q).1).2 = false ∧ (incB (incB (incB q).1).1).2 = false) ∨
      ((incB q).2 = false ∧ (incB (incB q).1).2 = true ∧ (incB (incB (incB q).1).1).2 = false) ∨
      ((incB q).2 = false ∧ (incB (incB q).1).2 = false ∧ (incB (incB (incB q).1).1).2 = true))
    {z : List Bool} {its : List Item} {r : List Bool × List Item × Bool} (hz : z ≠ []) (h : evNextX z its = some r) :
    Vis .A (cons false (enc zd z (encX (cons true (cons true (enc qd q (cons false (cons true
        (app [true, false, false, false] (rep m [true, false, true, false] (cons true (cons false Y)))))))))
      (cons true (cons true (enc qd (incB (incB (incB q).1).1).1 (cons false (cons true
        (rep (m + 1) [false, false, true, false] (cons false (cons false Y')))))))) its true)))
      .D (cons false (enc zd r.1 (encX (cons true (cons true (enc qd q (cons false (cons true
        (app [true, false, false, false] (rep m [true, false, true, false] (cons true (cons false Y)))))))))
      (cons true (cons true (enc qd (incB (incB (incB q).1).1).1 (cons false (cons true
        (rep (m + 1) [false, false, true, false] (cons false (cons false Y')))))))) r.2.1 r.2.2))) :=
  event_visX (tail_b2 q hq m hY hw) hz h

/-! ## The end of the chain with R = 1^(r+1), any r -/

/-- B over R = 1^r and then a blank cell: out in C, every digit `1010` left as `0010`, the blank cell made 1. -/
theorem pB_end (r : Nat) (X : Tape) :
    Vis .B (rep r [true, false, true, false] (cons false X)) .C (rep r [false, false, true, false] (cons true X)) := by
  induction r with
  | zero => exact vB0 X
  | succ r ih => exact w_p_B_1010_BC_C ih

/-- **The end `01 [1^(r+1)]`** (a carry leaves R), then any tape starting with a blank cell, visited in A: out in E. -/
theorem end_R (r : Nat) (X : Tape) :
    Vis .A (cons false (cons true (rep (r + 1) [true, false, true, false] (cons false X)))) .E
      (cons false (cons true (app [false, true, true, false] (rep r [false, false, true, false] (cons true X))))) :=
  w_b01_A_01_EC_AD_E (w_p_E_1010_BC_C (pB_end r X)) w_p_A_0010_D

/-- **A return whose D1 is before the 11 of the last item**, Q = 0 1^k, R = 1^(r+1), any r. -/
theorem return_vis_a2_R (k r : Nat) (X : Tape) {z : List Bool} {its : List Item}
    {r' : List Bool × List Item × Bool} (hz : z ≠ []) (h : evNextX z its = some r') :
    Vis .A (cons false (enc zd z (encX (cons true (cons true (app [false, false, false, true] (rep k [false, true, false, true]
        (cons false (cons true (rep (r + 1) [true, false, true, false] (cons false X))))))))
      (cons true (cons false (rep (k + 1) [false, true, false, false]
        (cons false (cons true (app [false, true, true, false] (rep r [false, false, true, false] (cons true X)))))))) its true)))
      .D (cons false (enc zd r'.1 (encX (cons true (cons true (app [false, false, false, true] (rep k [false, true, false, true]
        (cons false (cons true (rep (r + 1) [true, false, true, false] (cons false X))))))))
      (cons true (cons false (rep (k + 1) [false, true, false, false]
        (cons false (cons true (app [false, true, true, false] (rep r [false, false, true, false] (cons true X)))))))) r'.2.1 r'.2.2))) :=
  event_visX (tail_a2 k (end_R r X)) hz h

/-- The last item with Q = 1^w and R = 1^(r+1), crossed B → A (no D1 in it). -/
theorem cross_end_R (w r : Nat) (X : Tape) :
    Vis .B (cons true (cons true (rep w [false, true, false, true] (cons false (cons true (rep (r + 1) [true, false, true, false] (cons false X)))))))
      .A (crossOut w (cons true (app [false, true, true, false] (rep r [false, false, true, false] (cons true X))))) :=
  cross_end w (end_R r X)

/-- The last item with phases (3, 1) and R = 1^(r+1), crossed A → D. -/
theorem cross31_R (w r : Nat) (X : Tape) :
    Vis .A (cons false (cons true (rep w [false, true, false, true] (cons false (cons true (rep (r + 1) [true, false, true, false] (cons false X)))))))
      .D (cons false (cons false (rep w [false, true, false, false]
        (cons false (cons true (app [false, true, true, false] (rep r [false, false, true, false] (cons true X)))))))) :=
  cross31 w (end_R r X)

/-! ## The whole return, left words included -/

/-- **A return as a move between configurations of the stage layout**: from the event (left words `us`, Z, items
`its` and the tail `T0`) to the next one (`linc` on the left, `evNextX` on the right, the tail now `T1`), whenever
the tail takes its carry as a P carry would (`PS`). -/
theorem return_event (BL : Tape) {n : Nat} {us us' : List LU} {T0 T1 : Tape}
    (hT : PS (cons true (cons false T0)) (cons true (cons false T1))) {z : List Bool} {its : List Item}
    {r : List Bool × List Item × Bool} (hl : linc n us = some us') (hz : z ≠ []) (h : evNextX z its = some r) :
    ∃ t, steps t ⟨cons false (lenc BL us), cons false (enc zd z (encX T0 T1 its true)), .A⟩ =
      some ⟨cons false (lenc BL us'), cons false (enc zd r.1 (encX T0 T1 r.2.1 r.2.2)), .A⟩ := by
  obtain ⟨t1, h1⟩ := event_visX hT hz h false (lenc BL us)
  obtain ⟨t2, h2⟩ := left_end BL hl (enc zd r.1 (encX T0 T1 r.2.1 r.2.2))
  exact ⟨_, steps_seq trans h1 h2⟩

end H55410M
