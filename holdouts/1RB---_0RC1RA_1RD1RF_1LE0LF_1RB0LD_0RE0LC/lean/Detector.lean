import Twin

/-!
# The twin pair's "no break" condition is the non-halting of one 7-state machine

`Twin.lean` ties 1RB---_0RC1RA_1RD1RF_1LE0LF_1RB0LD_0RE0LC to its twin 1RB0LD_0RC1RA_1RD1RF_1LA0LE_0RA0LC_0RA---
under the condition `NoBreak`.  Here that condition is pinned down exactly, two ways:

* `noBreak_iff_not_halts_both`: `NoBreak` holds exactly when **neither machine halts**.  Both breaks of this pair
  are halts (A reading 1 is this machine's halt, F reading 1 after C read 1 is the twin's), so the condition is not
  weaker than settling both machines; it is the same question.
* `noBreak_iff_det`: `NoBreak` holds exactly when the 7-state machine

      1RB---_0RC1RA_1RD1RG_1LE0LF_1RB0LD_0RE0LC_0RE---

  never halts from blank tape.  It is this machine with state F split in two (G is "F entered from C reading 1",
  the twin's F); it halts at the first break.  Accelerated runs of it bound the first break from below.
-/

namespace H87823

open TM

namespace Det

inductive St where
  | A | B | C | D | E | F | G
  deriving DecidableEq, Repr

def trans : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => none
  | .B, false => some (false, .R, .C)
  | .B, true => some (true, .R, .A)
  | .C, false => some (true, .R, .D)
  | .C, true => some (true, .R, .G)
  | .D, false => some (true, .L, .E)
  | .D, true => some (false, .L, .F)
  | .E, false => some (true, .R, .B)
  | .E, true => some (false, .L, .D)
  | .F, false => some (false, .R, .E)
  | .F, true => some (false, .L, .C)
  | .G, false => some (false, .R, .E)
  | .G, true => none

def text : String := "1RB---_0RC1RA_1RD1RG_1LE0LF_1RB0LD_0RE0LC_0RE---"

abbrev Config := TM.Cfg St
abbrev step := TM.step trans
abbrev steps := TM.steps trans
abbrev init : Config := TM.blankCfg .A
abbrev HaltsFromBlank : Prop := TM.Halts trans init

/-- The state of this machine. -/
def toM : St → H87823.St
  | .A => .A | .B => .B | .C => .C | .D => .D | .E => .E | .F => .F | .G => .F

/-- The state of the twin. -/
def toT : St → Twin.St
  | .A => .A | .B => .B | .C => .C | .D => .D | .E => .A | .F => .E | .G => .F

def pm (e : Config) : H87823.Config := ⟨e.l, e.r, toM e.st⟩
def pt (e : Config) : Twin.Config := ⟨e.l, e.r, toT e.st⟩

theorem lock_proj (e : Config) : Lock (pm e) (pt e) := by
  obtain ⟨l, r, s⟩ := e
  refine ⟨rfl, rfl, ?_⟩
  cases s <;> rfl

/-- One step of the detector is one locked step of the pair; the detector halts exactly at a break. -/
theorem step_proj (e : Config) :
    (step e = none ↔ Break (pm e) (pt e)) ∧
    (∀ e', step e = some e' → H87823.step (pm e) = some (pm e') ∧ Twin.step (pt e) = some (pt e')) := by
  obtain ⟨l, r, s⟩ := e
  cases s <;> cases hx : r 0 <;>
    refine ⟨?_, ?_⟩ <;>
    first
    | (constructor
       · intro h; simp [step, TM.step, trans, hx] at h
       · intro h; cases h <;> simp_all [pm, pt, toM, toT])
    | (constructor
       · intro _; first
           | exact Break.A_A_1 _ _ rfl rfl hx
           | exact Break.F_F_1 _ _ rfl rfl hx
       · intro _; simp [step, TM.step, trans, hx])
    | (intro e' h
       simp [step, TM.step, trans, hx] at h
       subst h
       simp [pm, pt, toM, toT, H87823.step, Twin.step, TM.step, H87823.trans, Twin.trans, hx])
    | (intro e' h; simp [step, TM.step, trans, hx] at h)

theorem steps_succ' {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (n : Nat) (c : TM.Cfg Q) :
    TM.steps δ (n + 1) c = (TM.steps δ n c).bind (TM.step δ) := by
  induction n generalizing c with
  | zero => cases h : TM.step δ c <;> simp [TM.steps, h]
  | succ n ih =>
    cases h : TM.step δ c with
    | none => simp [TM.steps, h]
    | some c' => rw [TM.steps_succ_of_step δ _ h, TM.steps_succ_of_step δ _ h, ih]

/-- Every configuration of the detector's run projects onto the two locked runs. -/
theorem run_proj (n : Nat) (e : Config) (he : steps n init = some e) : Run n (pm e) (pt e) := by
  induction n generalizing e with
  | zero => simp [steps, TM.steps] at he; subst he; exact ⟨rfl, rfl⟩
  | succ n ih =>
    change TM.steps trans (n + 1) init = some e at he
    rw [steps_succ'] at he
    cases h0 : steps n init with
    | none => simp [h0] at he
    | some e0 =>
      simp [h0] at he
      obtain ⟨hm, ht⟩ := ih e0 h0
      obtain ⟨h1, h2⟩ := (step_proj e0).2 e he
      exact ⟨steps_seq H87823.trans hm (by simp [TM.steps, h1] : TM.steps H87823.trans 1 (pm e0) = some (pm e)),
             steps_seq Twin.trans ht (by simp [TM.steps, h2] : TM.steps Twin.trans 1 (pt e0) = some (pt e))⟩

theorem defined_of_not_halts (h : ¬ HaltsFromBlank) (n : Nat) : ∃ e, steps n init = some e := by
  induction n with
  | zero => exact ⟨init, rfl⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    cases hs : step e with
    | none => exact absurd ⟨n, e, he, hs⟩ h
    | some e' => exact ⟨e', by change TM.steps trans (n + 1) init = some e'; rw [steps_succ', show TM.steps trans n init = some e from he]; simpa using hs⟩

end Det

/-- **The condition is the non-halting of the 7-state detector** `1RB---_0RC1RA_1RD1RG_1LE0LF_1RB0LD_0RE0LC_0RE---`. -/
theorem noBreak_iff_det : NoBreak ↔ ¬ Det.HaltsFromBlank := by
  constructor
  · intro nb
    apply not_halts_of_forall
    intro n
    induction n with
    | zero => exact ⟨_, rfl⟩
    | succ n ih =>
      obtain ⟨e, he⟩ := ih
      cases hs : Det.step e with
      | none => exact absurd ((Det.step_proj e).1.1 hs) (nb n _ _ (Det.run_proj n e he) (Det.lock_proj e))
      | some e' => exact ⟨e', by
          change TM.steps Det.trans (n + 1) Det.init = some e'; rw [Det.steps_succ', he]; simpa using hs⟩
  · intro nh n c d hr hl hb
    obtain ⟨e, he⟩ := Det.defined_of_not_halts nh n
    obtain ⟨hm, ht⟩ := Det.run_proj n e he
    have hc : c = Det.pm e := by rw [hr.1] at hm; exact Option.some.inj hm
    have hd : d = Det.pt e := by rw [hr.2] at ht; exact Option.some.inj ht
    subst hc hd
    exact nh ⟨n, e, he, (Det.step_proj e).1.2 hb⟩

/-- **The condition is the same question as the two machines' own**: no break ever comes exactly when neither
machine halts.  (Both breaks of this pair are halting reads.) -/
theorem noBreak_iff_not_halts_both : NoBreak ↔ ¬ HaltsFromBlank ∧ ¬ Twin.HaltsFromBlank := by
  constructor
  · exact not_halts_of_noBreak
  · rintro ⟨h1, h2⟩ n c d hr hl hb
    obtain ⟨_, hrr, _⟩ := hl
    cases hb with
    | A_A_1 hs _ hx =>
      apply h1
      refine ⟨n, c, hr.1, ?_⟩
      obtain ⟨l, r, s⟩ := c
      simp only at hs hx; subst hs
      simp [TM.step, trans, hx]
    | F_F_1 _ hs hx =>
      apply h2
      refine ⟨n, d, hr.2, ?_⟩
      obtain ⟨l, r, s⟩ := d
      simp only at hs hrr; subst hs hrr
      simp [TM.step, Twin.trans, hx]

end H87823
