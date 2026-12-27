import Machine
import TM.MapOrbit

/-!
# 1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE and 1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD are one machine

Rename the states of the second machine by A→D, B→A, C→B, D→C (E and F stay).  The two tables then differ in two
entries only: A1 is `1RF` here and `0RF` there, F1 is `0LE` here and `0LC` there.  F is entered only from A reading
1, and three steps from there do the same in both: `x [1] 1` becomes `[x] 1 0` with the head in A on x; and if the
cell right of the head is 0, both halt.  So from every configuration outside F the two machines halt or do not halt
together (`halts_iff_twin`): this machine from blank tape is the other one started in its state B
(`halts_iff_twin_blank`).
-/

namespace H38519

open TM

/-- The table of 1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD with its states renamed A→D, B→A, C→B, D→C. -/
def twin : St → Bool → Option (Bool × Dir × St)
  | .D, false => some (true, .R, .A)
  | .D, true => some (false, .R, .E)
  | .A, false => some (true, .R, .B)
  | .A, true => some (false, .R, .F)
  | .B, false => some (true, .L, .C)
  | .B, true => some (true, .R, .D)
  | .C, false => some (true, .L, .A)
  | .C, true => some (true, .L, .C)
  | .E, false => some (true, .R, .D)
  | .E, true => some (true, .L, .A)
  | .F, false => none
  | .F, true => some (false, .L, .C)

/-- One step, or the three steps through F at once. -/
def big (c : Config) : Option Config :=
  match c.st, c.r 0 with
  | .A, true => match c.r 1 with
    | false => none
    | true => some ⟨tail c.l, cons (c.l 0) (cons true (cons false (tail (tail c.r)))), .A⟩
  | _, _ => step c

/-- Both machines are followed outside F. -/
def Rel (s c : Config) : Prop := c = s ∧ s.st ≠ .F

theorem eta (r : Tape) : r = cons (r 0) (tail r) := by funext n; cases n <;> rfl

theorem lands_this (s c : Config) (h : Rel s c) : Lands trans Rel c (big s) := by
  obtain ⟨rfl, hF⟩ := h
  obtain ⟨l, r, q⟩ := c
  rw [eta r]
  generalize r 0 = a
  generalize tail r = r
  cases q <;> cases a
  case A.true =>
    rw [eta r]
    generalize r 0 = b
    generalize tail r = r
    cases b
    · exact ⟨1, _, rfl, rfl⟩
    · exact ⟨_, ⟨2, rfl⟩, rfl, by simp⟩
  case F.false => exact absurd rfl hF
  case F.true => exact absurd rfl hF
  all_goals exact ⟨_, ⟨0, rfl⟩, rfl, by simp⟩

theorem lands_twin (s c : Config) (h : Rel s c) : Lands twin Rel c (big s) := by
  obtain ⟨rfl, hF⟩ := h
  obtain ⟨l, r, q⟩ := c
  rw [eta r]
  generalize r 0 = a
  generalize tail r = r
  cases q <;> cases a
  case A.true =>
    rw [eta r]
    generalize r 0 = b
    generalize tail r = r
    cases b
    · exact ⟨1, _, rfl, rfl⟩
    · exact ⟨_, ⟨2, rfl⟩, rfl, by simp⟩
  case F.false => exact absurd rfl hF
  case F.true => exact absurd rfl hF
  all_goals exact ⟨_, ⟨0, rfl⟩, rfl, by simp⟩

/-- **From every configuration outside F, this machine halts if and only if its twin does.** -/
theorem halts_iff_twin (c : Config) (h : c.st ≠ .F) : TM.Halts trans c ↔ TM.Halts twin c :=
  (halts_iff_orbit (next := big) (Rel := Rel) ⟨0, c, rfl, rfl, h⟩ lands_this).trans
    (halts_iff_orbit (next := big) (Rel := Rel) ⟨0, c, rfl, rfl, h⟩ lands_twin).symm

/-- From blank tape: the twin is then in the state it calls B. -/
theorem halts_iff_twin_blank : HaltsFromBlank ↔ TM.Halts twin (blankCfg .A) :=
  halts_iff_twin _ (by simp [blankCfg])

end H38519
