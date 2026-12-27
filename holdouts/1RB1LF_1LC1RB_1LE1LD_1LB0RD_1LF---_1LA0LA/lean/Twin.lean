import Machine
import TM.MapOrbit

/-!
# 1RB1LF_1LC1RB_1LE1LD_1LB0RD_1LF---_1LA0LA and 1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF are one machine

Rename the states of the second machine by C→A, D→B, E→C, F→D, A→E, B→F.  The two tables then differ in two entries
only: C0 is `1LE` here and `0LE` there, E0 is `1LF` here and `1RF` there.  E is entered only from C reading 0.  If the
cell on the left is 1, both halt; if it is 0, this machine makes two steps and the other four, and both leave `1 1`
with the head on the next cell to the left in state F.  So from every configuration outside E the two machines halt or
do not halt together (`halts_iff_twin`).
-/

namespace H34090

open TM

/-- The table of 1RB---_1LC0LC_1RD1LB_1LE1RD_0LA1LF_1LD0RF with its states renamed C→A, D→B, E→C, F→D, A→E, B→F. -/
def twin : St → Bool → Option (Bool × Dir × St)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .F)
  | .B, false => some (true, .L, .C)
  | .B, true => some (true, .R, .B)
  | .C, false => some (false, .L, .E)
  | .C, true => some (true, .L, .D)
  | .D, false => some (true, .L, .B)
  | .D, true => some (false, .R, .D)
  | .E, false => some (true, .R, .F)
  | .E, true => none
  | .F, false => some (true, .L, .A)
  | .F, true => some (false, .L, .A)

/-- One step, or the steps through E at once. -/
def big (c : Config) : Option Config :=
  match c.st, c.r 0 with
  | .C, false => match c.l 0 with
    | true => none
    | false => some ⟨tail (tail c.l), cons (c.l 1) (cons true (cons true (tail c.r))), .F⟩
  | _, _ => step c

/-- Both machines are followed outside E. -/
def Rel (s c : Config) : Prop := c = s ∧ s.st ≠ .E

theorem eta (r : Tape) : r = cons (r 0) (tail r) := by funext n; cases n <;> rfl

theorem lands_this (s c : Config) (h : Rel s c) : Lands trans Rel c (big s) := by
  obtain ⟨rfl, hF⟩ := h
  obtain ⟨l, r, q⟩ := c
  rw [eta r]
  generalize r 0 = a
  generalize tail r = r
  cases q <;> cases a
  case C.false =>
    rw [eta l]
    generalize l 0 = b
    generalize tail l = l
    cases b
    · exact ⟨_, ⟨1, rfl⟩, rfl, by simp⟩
    · exact ⟨1, _, rfl, rfl⟩
  case E.false => exact absurd rfl hF
  case E.true => exact absurd rfl hF
  all_goals exact ⟨_, ⟨0, rfl⟩, rfl, by simp⟩

theorem lands_twin (s c : Config) (h : Rel s c) : Lands twin Rel c (big s) := by
  obtain ⟨rfl, hF⟩ := h
  obtain ⟨l, r, q⟩ := c
  rw [eta r]
  generalize r 0 = a
  generalize tail r = r
  cases q <;> cases a
  case C.false =>
    rw [eta l]
    generalize l 0 = b
    generalize tail l = l
    cases b
    · exact ⟨_, ⟨3, rfl⟩, rfl, by simp⟩
    · exact ⟨1, _, rfl, rfl⟩
  case E.false => exact absurd rfl hF
  case E.true => exact absurd rfl hF
  all_goals exact ⟨_, ⟨0, rfl⟩, rfl, by simp⟩

/-- **From every configuration outside E, this machine halts if and only if its twin does.** -/
theorem halts_iff_twin (c : Config) (h : c.st ≠ .E) : TM.Halts trans c ↔ TM.Halts twin c :=
  (halts_iff_orbit (next := big) (Rel := Rel) ⟨0, c, rfl, rfl, h⟩ lands_this).trans
    (halts_iff_orbit (next := big) (Rel := Rel) ⟨0, c, rfl, rfl, h⟩ lands_twin).symm

/-- From blank tape: the twin is then in the state it calls C. -/
theorem halts_iff_twin_blank : HaltsFromBlank ↔ TM.Halts twin (blankCfg .A) :=
  halts_iff_twin _ (by simp [blankCfg])

end H34090
