import MirrorStage

/-!
# 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- never halts if every change of stage returns to the stage layout

An *event* (`Ev`) is a configuration of the mirrored table (`MMachine.lean`) in the stage layout of the family:
the head in state A on the event cell, base-3 left words `us` on its left, and `0 [Z] (11 [Q] 01 [P] 10)* 11 [Q] 01 [R]`
on its right, with any tapes `BL` and `B` beyond them. `chain_event` (in `MStage.lean`) moves an event to the next
one whenever `linc` and `evNext` are defined. They are undefined only at a *change of stage* (a carry leaves R or
reaches the end of the left words): that is where the stage follower runs the machine cell by cell.

`not_halts_of_stage_changes`: if the run from blank tape reaches an event, and from every event of that run at which
the law is undefined the run reaches another event (`StageChanges`), then this machine never halts from blank tape.
So the halting question is reduced to the change of stage. Written by hand; kernel only.
-/

namespace H55410M

open TM

/-- An event of the stage layout. -/
def Ev (c : Config) : Prop :=
  ∃ (BL B : Tape) (us : List LU) (z : List Bool) (its : List Item) (l : Item),
    c = ⟨cons false (lenc BL us), cons false (enc zd z (encT B its l)), .A⟩

/-- The chain law with at least one step. -/
theorem chain_event_pos (BL B : Tape) {n : Nat} {us us' : List LU} {z : List Bool} {its : List Item} {l : Item}
    {r : List Bool × List Item × Item} (hl : linc n us = some us') (h : evNext z its l = some r) :
    ∃ t, steps (t + 1) ⟨cons false (lenc BL us), cons false (enc zd z (encT B its l)), .A⟩ =
      some ⟨cons false (lenc BL us'), cons false (enc zd r.1 (encT B r.2.1 r.2.2)), .A⟩ := by
  obtain ⟨t1, h1⟩ := event_right (B := B) h (lenc BL us)
  obtain ⟨t2, h2⟩ := left_end BL hl (enc zd r.1 (encT B r.2.1 r.2.2))
  cases t1 with
  | zero =>
    have e := congrArg TM.Cfg.st (Option.some.inj h1)
    cases e
  | succ s =>
    refine ⟨s + t2, ?_⟩
    have e : s + t2 + 1 = (s + 1) + t2 := by omega
    rw [e]
    exact steps_seq trans h1 h2

/-- The condition: the run from blank tape (of the mirrored table, which is this machine's run, `halts_iff_mirror_A`)
reaches an event, and every event of the run at which the law is undefined (a change of stage) is followed, at
least one step later, by another event. -/
def StageChanges : Prop :=
  (∃ t c, steps t init = some c ∧ Ev c) ∧
  ∀ (t : Nat) (BL B : Tape) (us : List LU) (z : List Bool) (its : List Item) (l : Item),
    steps t init = some ⟨cons false (lenc BL us), cons false (enc zd z (encT B its l)), .A⟩ →
    (∀ (n : Nat) (us' : List LU) (r : List Bool × List Item × Item), linc n us = some us' → evNext z its l ≠ some r) →
    ∃ s c', steps (s + 1) ⟨cons false (lenc BL us), cons false (enc zd z (encT B its l)), .A⟩ = some c' ∧ Ev c'

/-- From every event of the run, the run reaches another event at least one step later. -/
theorem next_event (H : StageChanges) {t : Nat} {c : Config} (ht : steps t init = some c) (hc : Ev c) :
    ∃ s c', steps (s + 1) c = some c' ∧ Ev c' := by
  obtain ⟨BL, B, us, z, its, l, rfl⟩ := hc
  by_cases hlaw : ∃ (n : Nat) (us' : List LU) (r : List Bool × List Item × Item),
      linc n us = some us' ∧ evNext z its l = some r
  · obtain ⟨n, us', r, hl, hr⟩ := hlaw
    obtain ⟨s, hs⟩ := chain_event_pos BL B hl hr
    exact ⟨s, _, hs, BL, B, us', r.1, r.2.1, r.2.2, rfl⟩
  · exact H.2 t BL B us z its l ht (fun n us' r hl hr => hlaw ⟨n, us', r, hl, hr⟩)

/-- Under the condition, the run reaches events at arbitrarily late steps. -/
theorem events_unbounded (H : StageChanges) : ∀ k, ∃ t c, k ≤ t ∧ steps t init = some c ∧ Ev c := by
  intro k
  induction k with
  | zero =>
    obtain ⟨t, c, ht, hc⟩ := H.1
    exact ⟨t, c, Nat.zero_le _, ht, hc⟩
  | succ k ih =>
    obtain ⟨t, c, hk, ht, hc⟩ := ih
    obtain ⟨s, c', hs, hc'⟩ := next_event H ht hc
    exact ⟨t + (s + 1), c', by omega, steps_seq trans ht hs, hc'⟩

/-- **The reduction.** If every change of stage of the run returns to the stage layout (and the run reaches it),
this machine never halts from blank tape. -/
theorem not_halts_of_stage_changes (H : StageChanges) : ¬ H55410.HaltsFromBlank := by
  rw [halts_iff_mirror_A]
  apply not_halts_of_forall
  intro n
  obtain ⟨t, c, hk, ht, _⟩ := events_unbounded H n
  obtain ⟨d, hd⟩ := steps_le trans (a := n) (b := t - n) (by rw [Nat.add_sub_cancel' hk]; exact ht)
  exact ⟨d, hd⟩

end H55410M
