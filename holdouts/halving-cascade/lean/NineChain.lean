import Nine
import Chain

/-!
# The chain in the nine machines

Written by `py/nine_chain.py`.  For each machine: what it does when `c` runs into the blank end (`…_end`), and the result:
**if it halts from blank tape, it came through S1, S2, S3 and then `c> 0 0 R`, with the same tape `R` behind each time**
(`…_chain`; for the mirrored ones the statement is about the table with left and right exchanged).
-/

namespace Nine

open TM Core

set_option linter.unusedSimpArgs false

theorem blank_at (n : Nat) : blank n = false := rfl

/-- `Good` for tapes with few cells written. -/
macro "good" : tactic => `(tactic| (
  refine ⟨fun o => ?_, fun _ h => ?_, fun h => ?_⟩
  · dsimp only at o
    repeat (first
      | exact occ_blank o (fun h => by obtain ⟨_, _, j, h⟩ := h; cases h)
      | (rcases occ_cons o with h | o
         · obtain ⟨h0, h1, j, h2⟩ := h
           first | cases h0; done | cases h1; done | (match j with | 0 => cases h2 | 1 => cases h2 | j + 2 => cases h2)))
  · simp_all [cons_zero, cons_one, blank_at]
  · first | cases h | simp_all))

/-- `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` -/
def H5380_e : Role → St
  | .b => St.E | .c => St.F | .a => St.C | .f => St.D

def H5380_E : End := fun L => ⟨tail L, cons (L 0) (cons true (cons false (cons true blank))), .f⟩

theorem H5380_end : HasEnd H5380 H5380_e St.D H5380_E := fun L =>
  ⟨5, _, by decide, rfl, rfl, by simp [H5380_E, tail_cons, tail_blank, cons_false_blank], Or.inl rfl⟩

theorem H5380_good : GoodEnd H5380_E := by
  intro L hL
  simp only [H5380_E, hL]
  good

theorem H5380_chain (h : Halts H5380 (blankCfg St.A)) :
    GoesThrough H5380 H5380_e St.D H5380_E (blankCfg St.A) ⟨blank, (cons true (cons true blank)), .a⟩ := by
  exact halts_chain H5380 (e := H5380_e) (by core_tac) H5380_end H5380_good (n0 := 2) (d := ⟨blank, (cons true (cons true blank)), St.C⟩)
    (by simp [steps, step, H5380, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩ (by good) h

/-- `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` -/
def H144929_e : Role → St
  | .b => St.D | .c => St.E | .a => St.C | .f => St.B

def H144929_E : End := fun L => ⟨tail L, cons (L 0) (cons true (cons true (cons true blank))), .a⟩

theorem H144929_end : HasEnd (mir H144929) H144929_e St.B H144929_E := fun L =>
  ⟨5, _, by decide, rfl, rfl, by simp [H144929_E, tail_cons, tail_blank, cons_false_blank], Or.inl rfl⟩

theorem H144929_good : GoodEnd H144929_E := by
  intro L hL
  simp only [H144929_E, hL]
  good

theorem H144929_chain (h : Halts H144929 (blankCfg St.A)) :
    GoesThrough (mir H144929) H144929_e St.B H144929_E (blankCfg St.A) ⟨blank, (cons false (cons true blank)), .f⟩ := by
  rw [halts_blank_mir] at h
  exact halts_chain (mir H144929) (e := H144929_e) (by core_tac) H144929_end H144929_good (n0 := 1) (d := ⟨blank, (cons false (cons true blank)), St.B⟩)
    (by simp [steps, step, H144929, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩ (by good) h

/-- `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` -/
def H78071_e : Role → St
  | .b => St.E | .c => St.F | .a => St.D | .f => St.C

def H78071_E : End := fun L => ⟨(cons true (cons true (cons true L))), blank, .f⟩

theorem H78071_end : HasEnd H78071 H78071_e St.C H78071_E := fun L =>
  ⟨3, _, by decide, rfl, rfl, by simp [H78071_E, tail_cons, tail_blank, cons_false_blank], Or.inl rfl⟩

theorem H78071_good : GoodEnd H78071_E := by
  intro L hL
  simp only [H78071_E, hL]
  good

theorem H78071_chain (h : Halts H78071 (blankCfg St.A)) :
    GoesThrough H78071 H78071_e St.C H78071_E (blankCfg St.A) ⟨(cons true (cons true blank)), blank, .f⟩ := by
  exact halts_chain H78071 (e := H78071_e) (by core_tac) H78071_end H78071_good (n0 := 2) (d := ⟨(cons true (cons true blank)), blank, St.C⟩)
    (by simp [steps, step, H78071, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩ (by good) h

/-- `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` -/
def H25733_e : Role → St
  | .b => St.C | .c => St.D | .a => St.B | .f => St.A

def H25733_E : End := fun L => ⟨(cons true (cons true (cons false L))), blank, .f⟩

theorem H25733_end : HasEnd (mir H25733) H25733_e St.A H25733_E := fun L =>
  ⟨3, _, by decide, rfl, rfl, by simp [H25733_E, tail_cons, tail_blank, cons_false_blank], Or.inl rfl⟩

theorem H25733_good : GoodEnd H25733_E := by
  intro L hL
  simp only [H25733_E, hL]
  good

theorem H25733_chain (h : Halts H25733 (blankCfg St.A)) :
    GoesThrough (mir H25733) H25733_e St.A H25733_E (blankCfg St.A) ⟨blank, blank, .f⟩ := by
  rw [halts_blank_mir] at h
  exact halts_chain (mir H25733) (e := H25733_e) (by core_tac) H25733_end H25733_good (n0 := 0) (d := ⟨blank, blank, St.A⟩)
    (by simp [steps, step, H25733, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩ (by good) h

/-- `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` -/
def H173888_e : Role → St
  | .b => St.F | .c => St.A | .a => St.D | .f => St.E

def H173888_E : End := fun L => ⟨tail L, cons (L 0) (cons true (cons false (cons true blank))), .f⟩

theorem H173888_end : HasEnd H173888 H173888_e St.E H173888_E := fun L =>
  ⟨5, _, by decide, rfl, rfl, by simp [H173888_E, tail_cons, tail_blank, cons_false_blank], Or.inl rfl⟩

theorem H173888_good : GoodEnd H173888_E := by
  intro L hL
  simp only [H173888_E, hL]
  good

theorem H173888_chain (h : Halts H173888 (blankCfg St.A)) :
    GoesThrough H173888 H173888_e St.E H173888_E (blankCfg St.A) ⟨(cons true blank), (cons true (cons true blank)), .a⟩ := by
  exact halts_chain H173888 (e := H173888_e) (by core_tac) H173888_end H173888_good (n0 := 3) (d := ⟨(cons true blank), (cons true (cons true blank)), St.D⟩)
    (by simp [steps, step, H173888, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩ (by good) h

/-- `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` -/
def H129932_e : Role → St
  | .b => St.B | .c => St.C | .a => St.A | .f => St.F

def H129932_E : End := fun L => ⟨(cons true (cons true (cons false L))), blank, .f⟩

theorem H129932_end : HasEnd H129932 H129932_e St.F H129932_E := fun L =>
  ⟨3, _, by decide, rfl, rfl, by simp [H129932_E, tail_cons, tail_blank, cons_false_blank], Or.inl rfl⟩

theorem H129932_good : GoodEnd H129932_E := by
  intro L hL
  simp only [H129932_E, hL]
  good

theorem H129932_chain (h : Halts H129932 (blankCfg St.A)) :
    GoesThrough H129932 H129932_e St.F H129932_E (blankCfg St.A) ⟨blank, blank, .a⟩ := by
  exact halts_chain H129932 (e := H129932_e) (by core_tac) H129932_end H129932_good (n0 := 0) (d := ⟨blank, blank, St.A⟩)
    (by simp [steps, step, H129932, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩ (by good) h

/-- `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` -/
def H51276_e : Role → St
  | .b => St.B | .c => St.C | .a => St.A | .f => St.F

def H51276_E : End := fun L => ⟨tail L, cons (L 0) (cons true (cons true (cons true blank))), .a⟩

theorem H51276_end : HasEnd H51276 H51276_e St.F H51276_E := fun L =>
  ⟨5, _, by decide, rfl, rfl, by simp [H51276_E, tail_cons, tail_blank, cons_false_blank], Or.inl rfl⟩

theorem H51276_good : GoodEnd H51276_E := by
  intro L hL
  simp only [H51276_E, hL]
  good

theorem H51276_chain (h : Halts H51276 (blankCfg St.A)) :
    GoesThrough H51276 H51276_e St.F H51276_E (blankCfg St.A) ⟨blank, blank, .a⟩ := by
  exact halts_chain H51276 (e := H51276_e) (by core_tac) H51276_end H51276_good (n0 := 0) (d := ⟨blank, blank, St.A⟩)
    (by simp [steps, step, H51276, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩ (by good) h

/-- `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` -/
def H111043_e : Role → St
  | .b => St.A | .c => St.B | .a => St.F | .f => St.E

def H111043_E : End := fun L => ⟨(cons true (cons true (cons true L))), blank, .f⟩

theorem H111043_end : HasEnd H111043 H111043_e St.E H111043_E := fun L =>
  ⟨3, _, by decide, rfl, rfl, by simp [H111043_E, tail_cons, tail_blank, cons_false_blank], Or.inl rfl⟩

theorem H111043_good : GoodEnd H111043_E := by
  intro L hL
  simp only [H111043_E, hL]
  good

theorem H111043_chain (h : Halts H111043 (blankCfg St.A)) :
    GoesThrough H111043 H111043_e St.E H111043_E (blankCfg St.A) ⟨blank, blank, .b⟩ := by
  exact halts_chain H111043 (e := H111043_e) (by core_tac) H111043_end H111043_good (n0 := 0) (d := ⟨blank, blank, St.A⟩)
    (by simp [steps, step, H111043, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩ (by good) h

/-- `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` -/
def H28668_e : Role → St
  | .b => St.A | .c => St.B | .a => St.F | .f => St.E

def H28668_E : End := fun L => ⟨tail L, cons (L 0) (cons false (cons true (cons false blank))), .f⟩

theorem H28668_end : HasEnd H28668 H28668_e St.C H28668_E := fun L =>
  ⟨5, _, by decide, rfl, rfl, by simp [H28668_E, tail_cons, tail_blank, cons_false_blank], Or.inr ⟨rfl, rfl, rfl⟩⟩

theorem H28668_good : GoodEnd H28668_E := by
  intro L hL
  simp only [H28668_E, hL]
  good

theorem H28668_chain (h : Halts H28668 (blankCfg St.A)) :
    GoesThrough H28668 H28668_e St.C H28668_E (blankCfg St.A) ⟨blank, blank, .b⟩ := by
  exact halts_chain H28668 (e := H28668_e) (by core_tac) H28668_end H28668_good (n0 := 0) (d := ⟨blank, blank, St.A⟩)
    (by simp [steps, step, H28668, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩ (by good) h

end Nine
