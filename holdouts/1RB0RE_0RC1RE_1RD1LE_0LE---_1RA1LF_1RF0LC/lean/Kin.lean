import TM.SameTable
import Visit

/-!
# Two more machines with this table

The table of `1RB0RE_0RC1RE_1RD1LE_0LE---_1RA1LF_1RF0LC` (`H18046.trans`) with its states renamed is the table of two
more holdouts, each started in another state:

    1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD   (H180268)  states A B C D E F of H18046 are its B C D E A F, start E
    1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC              states A B C D E F of H18046 are its E F A B C D, start C

So the word map of `Visit.lean` decides them too: each never halts if the map can be applied for ever from its own
first visit word (`never_halts_180268_of_wIter`, `never_halts_C_of_wIter`), and the first 300 visits are defined
(`first_visits_E`, `first_visits_C`).
-/

namespace H18046

open TM

/-- **From any start: no halt while the word map is defined from the word of a visit that is reached.** -/
theorem never_halts_from {q : St} {n : Nat} {w : Nat × List (Bool × Nat)}
    (hr : TM.steps trans n (blankCfg q) = some ⟨blank, visitR w.1 w.2, .F⟩) (h : ∀ j, (wIter j w).isSome) :
    ¬ Halts trans (blankCfg q) := by
  rintro ⟨m, d, hd, hs⟩
  obtain ⟨w', hw⟩ := Option.isSome_iff_exists.1 (h (m + 1))
  obtain ⟨t, ht, hr2⟩ := wIter_sound _ w w' hw
  have hr' := steps_seq trans hr hr2
  obtain ⟨k, hk⟩ : ∃ k, n + t = m + (k + 1) := ⟨n + t - m - 1, by omega⟩
  rw [hk, steps_halt trans hd hs k] at hr'
  cases hr'

def wE : Nat × List (Bool × Nat) := (0, [(false, 4), (true, 1)])
def wC : Nat × List (Bool × Nat) := (0, [(false, 1), (true, 1)])

theorem reach_wE : TM.steps trans 71 (blankCfg St.E) = some ⟨blank, visitR wE.1 wE.2, .F⟩ := by
  have h := blank_reaches trans (n := 71) (q := St.E)
    (c := ⟨[], [false, true, false, true, false, true, false, true, false, true, false, true, true, false, false], .F⟩)
    (by decide)
  rw [h]
  simp only [FCfg.toCfg, app_nil, visitR, wE, encW]
  congr 2
  simp only [app, rep, cons_false_blank]

theorem reach_wC : TM.steps trans 26 (blankCfg St.C) = some ⟨blank, visitR wC.1 wC.2, .F⟩ := by
  have h := blank_reaches trans (n := 26) (q := St.C)
    (c := ⟨[], [false, true, false, true, false, true, true, false, false], .F⟩) (by decide)
  rw [h]
  simp only [FCfg.toCfg, app_nil, visitR, wC, encW]
  congr 2
  simp only [app, rep, cons_false_blank]

theorem first_visits_E : (wIter 300 wE).isSome = true := by decide +kernel
theorem first_visits_C : (wIter 300 wC).isSome = true := by decide +kernel

end H18046

namespace Kin18046

open TM

inductive S6 where
  | A | B | C | D | E | F
  deriving DecidableEq, Repr

/-- 1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD -/
def H180268 : S6 → Bool → Option (Bool × Dir × S6)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .F)
  | .B, false => some (true, .R, .C)
  | .B, true => some (false, .R, .A)
  | .C, false => some (false, .R, .D)
  | .C, true => some (true, .R, .A)
  | .D, false => some (true, .R, .E)
  | .D, true => some (true, .L, .A)
  | .E, false => some (false, .L, .A)
  | .E, true => none
  | .F, false => some (true, .R, .F)
  | .F, true => some (false, .L, .D)

/-- 1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC -/
def HC : S6 → Bool → Option (Bool × Dir × S6)
  | .A, false => some (true, .R, .B)
  | .A, true => some (true, .L, .C)
  | .B, false => some (false, .L, .C)
  | .B, true => none
  | .C, false => some (true, .R, .E)
  | .C, true => some (true, .L, .D)
  | .D, false => some (true, .R, .D)
  | .D, true => some (false, .L, .A)
  | .E, false => some (true, .R, .F)
  | .E, true => some (false, .R, .C)
  | .F, false => some (false, .R, .A)
  | .F, true => some (true, .R, .C)

def f1 : H18046.St → S6
  | .A => .B | .B => .C | .C => .D | .D => .E | .E => .A | .F => .F

def f2 : H18046.St → S6
  | .A => .E | .B => .F | .C => .A | .D => .B | .E => .C | .F => .D

theorem rename1 : ∀ q b, H180268 (f1 q) b = (H18046.trans q b).map (fun t => (t.1, t.2.1, f1 t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

theorem rename2 : ∀ q b, HC (f2 q) b = (H18046.trans q b).map (fun t => (t.1, t.2.1, f2 t.2.2)) := by
  intro q b; cases q <;> cases b <;> rfl

/-- **1RB1LF_1RC0RA_0RD1RA_1RE1LA_0LA---_1RF0LD never halts if the word map can be applied for ever from `wE`.** -/
theorem never_halts_180268_of_wIter (h : ∀ j, (H18046.wIter j H18046.wE).isSome) :
    ¬ Halts H180268 (blankCfg S6.A) := by
  have e := halts_rename H18046.trans H180268 f1 rename1 H18046.St.E
  exact fun hh => H18046.never_halts_from H18046.reach_wE h (e.1 hh)

/-- **1RB1LC_0LC---_1RE1LD_1RD0LA_1RF0RC_0RA1RC never halts if the word map can be applied for ever from `wC`.** -/
theorem never_halts_C_of_wIter (h : ∀ j, (H18046.wIter j H18046.wC).isSome) :
    ¬ Halts HC (blankCfg S6.A) := by
  have e := halts_rename H18046.trans HC f2 rename2 H18046.St.C
  exact fun hh => H18046.never_halts_from H18046.reach_wC h (e.1 hh)

end Kin18046
