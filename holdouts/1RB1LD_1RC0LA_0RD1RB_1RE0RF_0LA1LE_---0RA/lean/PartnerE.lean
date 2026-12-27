import Partner

/-!
# The fourth machine with table W

`1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF` is table W mirrored, with other names of the states, started in state E of
that table.  No run of table H from blank tape is in step with it from the beginning, but none is needed: after 103
steps table W is in F on a 0 with `0 0` to the left, a near-equal position (`Partner.rel_F`) of a tape for table H that
can be written down.  From there the engine of `Partner.lean` follows it.
-/

set_option autoImplicit false

namespace PartnerE

open TM StepPairs Partner
open Calm.Fast (Node)

/-- The tape after 103 steps, away from the head to the left. -/
def left : List Bool := [false, true, false, false, true, false, false, true]

/-- The tape for table H that goes with it. -/
def startE : Node := nodeOf ⟨[false, false] ++ left, [true, false, true, true, false, true], .F⟩

theorem reach : steps transW 103 (blankCfg .E) =
    some ⟨cons false (cons false (app left blank)), cons false (app [true, true, false, true] blank), .F⟩ := by
  have hw : (match Sync.wrun transW 103 ⟨List.replicate 20 false, List.replicate 20 false, .E⟩ with
      | .ok w => decide (trim w.l = [false, false] ++ left ∧ trim w.r = [false, true, true, false, true] ∧ w.st = .F)
      | _ => false) = true := by decide +kernel
  split at hw
  case h_2 => cases hw
  next w e =>
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true hw
  have h4 := Sync.wrun_ok transW 103 e blank blank
  rw [show Sync.emb ⟨List.replicate 20 false, List.replicate 20 false, .E⟩ blank blank = blankCfg H164391.St.E by
    simp [Sync.emb, blankCfg, cons_false_blank]] at h4
  rw [h4]
  simp only [Sync.emb]
  rw [← app_trim w.l, ← app_trim w.r, h1, h2, h3]
  rfl

theorem followsE : Follows .E startE := by
  refine ⟨103, _, ⟨cons false (cons false (app left blank)), cons true (cons false (app [true, true, false, true] blank)), .F⟩,
    0, reach, rel_F _ _, ⟨by simp, by simp, by simp⟩, ?_⟩
  simp only [steps_zero, Node.cfg, startE, nodeOf, Node.tl, Calm.den_push, Calm.den, Calm.Fast.fen, app_trim]
  rfl

/-- The table of `1RB1RA_1LC0RD_1LD1LB_1LE0LF_0RA---_0LB0LF`. -/
def transX : H164391.St → Bool → Option (Bool × Dir × H164391.St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .R, .A)
  | .B, false => some (true, .L, .C)
  | .B, true => some (false, .R, .D)
  | .C, false => some (true, .L, .D)
  | .C, true => some (true, .L, .B)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .L, .F)
  | .E, false => some (false, .R, .A)
  | .E, true => none
  | .F, false => some (false, .L, .B)
  | .F, true => some (false, .L, .F)

/-- The states of table W as states of this machine. -/
def ρX : H164391.St → H164391.St
  | .A => .B | .B => .C | .C => .D | .D => .E | .E => .A | .F => .F

/-- The mirror image, with the states renamed. -/
def img (c : Cfg H164391.St) : Cfg H164391.St := ⟨tail c.r, cons (c.r 0) c.l, ρX c.st⟩

theorem step_img (c : Cfg H164391.St) : TM.step transX (img c) = (TM.step transW c).map img := by
  obtain ⟨l, r, q⟩ := c
  have e := cons_head_tail l
  cases q <;> cases h : r 0 <;> simp [TM.step, img, ρX, transX, transW, h, e]

theorem steps_img : ∀ (n : Nat) {c c' : Cfg H164391.St}, steps transW n c = some c' → steps transX n (img c) = some (img c')
  | 0, c, c', e => by cases e; rfl
  | n + 1, c, c', e => by
    cases hs : TM.step transW c with
    | none => simp [steps, hs] at e
    | some d =>
      rw [steps_succ_of_step _ _ hs] at e
      have h1 : TM.step transX (img c) = some (img d) := by rw [step_img, hs]; rfl
      rw [steps_succ_of_step _ _ h1]
      exact steps_img n e

theorem img_blank : img (blankCfg .E) = blankCfg .A := by
  simp only [img, blankCfg, ρX, tail_blank]
  rw [show (blank : Tape) 0 = false from rfl, cons_false_blank]

/-- A long run of table W from state E is a long run of this machine from blank tape. -/
theorem long {N : Nat} (h : ∃ c, steps transW N (blankCfg .E) = some c) : ∃ c, steps transX N (blankCfg .A) = some c := by
  obtain ⟨c, hc⟩ := h
  have := steps_img N hc
  rw [img_blank] at this
  exact ⟨_, this⟩

end PartnerE

#print axioms PartnerE.long
#print axioms PartnerE.followsE
