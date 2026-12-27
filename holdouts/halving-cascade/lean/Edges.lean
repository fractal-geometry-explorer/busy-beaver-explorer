import Leaps
import NineChain

/-!
# The ends of the tape of the nine machines, for the runs from defect to defect

Written by `py/leaps.py` from `NineChain.lean`: the blank right end as a move on rows, and the run from blank tape.
-/

namespace Leapt

open TM Core Ground Nine

set_option linter.unusedSimpArgs false

theorem empty_cells : Row.cells ⟨false, 0, []⟩ = blank := rfl

/-- A machine makes `N` steps if its mirror image does. -/
theorem of_mir {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {q : Q} {N : Nat}
    (h : ∃ c, steps (mir δ) N (blankCfg q) = some c) : ∃ c, steps δ N (blankCfg q) = some c := by
  obtain ⟨c, hc⟩ := h
  have := steps_mir (mir δ) N (blankCfg q)
  rw [mirC_blank, mir_mir, hc] at this
  exact ⟨_, this⟩

/-- `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC` -/
def H5380g : Edge H5380_E where
  e := fun L => ⟨(pop L).2, push (pop L).1 (push true (push false (push true ⟨false, 0, []⟩))), .f⟩
  h := fun l => by simp [Conf.cfg, H5380_E, push_cells, pop_cells l, empty_cells]

def H5380s : Conf Role := ⟨⟨false, 0, []⟩, (push true (push true ⟨false, 0, []⟩)), .a⟩

/-- The run counts `N` moves of the core. -/
def H5380leaps (N : Nat) : Bool :=
  match detour H5380g 10000 0 H5380s with
  | some (k, z) => play H5380g N N k z
  | none => false

theorem H5380leaps_sound {N : Nat} (h : H5380leaps N = true) : ∃ c, steps H5380 N (blankCfg St.A) = some c :=
  runs_of_play (e := H5380_e) (f2 := St.D) (by core_tac) H5380_end H5380g (n0 := 2) (d := ⟨blank, (cons true (cons true blank)), St.C⟩) (c := ⟨blank, (cons true (cons true blank)), .a⟩) (x := H5380s)
    (by simp [steps, step, H5380, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩
    (by simp [Conf.cfg, H5380s, push_cells, empty_cells]) h

/-- `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA` -/
def H144929g : Edge H144929_E where
  e := fun L => ⟨(pop L).2, push (pop L).1 (push true (push true (push true ⟨false, 0, []⟩))), .a⟩
  h := fun l => by simp [Conf.cfg, H144929_E, push_cells, pop_cells l, empty_cells]

def H144929s : Conf Role := ⟨⟨false, 0, []⟩, (push false (push true ⟨false, 0, []⟩)), .f⟩

/-- The run counts `N` moves of the core. -/
def H144929leaps (N : Nat) : Bool :=
  match detour H144929g 10000 0 H144929s with
  | some (k, z) => play H144929g N N k z
  | none => false

theorem H144929leaps_sound {N : Nat} (h : H144929leaps N = true) : ∃ c, steps (mir H144929) N (blankCfg St.A) = some c :=
  runs_of_play (e := H144929_e) (f2 := St.B) (by core_tac) H144929_end H144929g (n0 := 1) (d := ⟨blank, (cons false (cons true blank)), St.B⟩) (c := ⟨blank, (cons false (cons true blank)), .f⟩) (x := H144929s)
    (by simp [steps, step, H144929, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩
    (by simp [Conf.cfg, H144929s, push_cells, empty_cells]) h

/-- `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD` -/
def H78071g : Edge H78071_E where
  e := fun L => ⟨(push true (push true (push true L))), ⟨false, 0, []⟩, .f⟩
  h := fun l => by simp [Conf.cfg, H78071_E, push_cells, pop_cells l, empty_cells]

def H78071s : Conf Role := ⟨(push true (push true ⟨false, 0, []⟩)), ⟨false, 0, []⟩, .f⟩

/-- The run counts `N` moves of the core. -/
def H78071leaps (N : Nat) : Bool :=
  match detour H78071g 10000 0 H78071s with
  | some (k, z) => play H78071g N N k z
  | none => false

theorem H78071leaps_sound {N : Nat} (h : H78071leaps N = true) : ∃ c, steps H78071 N (blankCfg St.A) = some c :=
  runs_of_play (e := H78071_e) (f2 := St.C) (by core_tac) H78071_end H78071g (n0 := 2) (d := ⟨(cons true (cons true blank)), blank, St.C⟩) (c := ⟨(cons true (cons true blank)), blank, .f⟩) (x := H78071s)
    (by simp [steps, step, H78071, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩
    (by simp [Conf.cfg, H78071s, push_cells, empty_cells]) h

/-- `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---` -/
def H25733g : Edge H25733_E where
  e := fun L => ⟨(push true (push true (push false L))), ⟨false, 0, []⟩, .f⟩
  h := fun l => by simp [Conf.cfg, H25733_E, push_cells, pop_cells l, empty_cells]

def H25733s : Conf Role := ⟨⟨false, 0, []⟩, ⟨false, 0, []⟩, .f⟩

/-- The run counts `N` moves of the core. -/
def H25733leaps (N : Nat) : Bool :=
  match detour H25733g 10000 0 H25733s with
  | some (k, z) => play H25733g N N k z
  | none => false

theorem H25733leaps_sound {N : Nat} (h : H25733leaps N = true) : ∃ c, steps (mir H25733) N (blankCfg St.A) = some c :=
  runs_of_play (e := H25733_e) (f2 := St.A) (by core_tac) H25733_end H25733g (n0 := 0) (d := ⟨blank, blank, St.A⟩) (c := ⟨blank, blank, .f⟩) (x := H25733s)
    (by simp [steps, step, H25733, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩
    (by simp [Conf.cfg, H25733s, push_cells, empty_cells]) h

/-- `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF` -/
def H173888g : Edge H173888_E where
  e := fun L => ⟨(pop L).2, push (pop L).1 (push true (push false (push true ⟨false, 0, []⟩))), .f⟩
  h := fun l => by simp [Conf.cfg, H173888_E, push_cells, pop_cells l, empty_cells]

def H173888s : Conf Role := ⟨(push true ⟨false, 0, []⟩), (push true (push true ⟨false, 0, []⟩)), .a⟩

/-- The run counts `N` moves of the core. -/
def H173888leaps (N : Nat) : Bool :=
  match detour H173888g 10000 0 H173888s with
  | some (k, z) => play H173888g N N k z
  | none => false

theorem H173888leaps_sound {N : Nat} (h : H173888leaps N = true) : ∃ c, steps H173888 N (blankCfg St.A) = some c :=
  runs_of_play (e := H173888_e) (f2 := St.E) (by core_tac) H173888_end H173888g (n0 := 3) (d := ⟨(cons true blank), (cons true (cons true blank)), St.D⟩) (c := ⟨(cons true blank), (cons true (cons true blank)), .a⟩) (x := H173888s)
    (by simp [steps, step, H173888, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩
    (by simp [Conf.cfg, H173888s, push_cells, empty_cells]) h

/-- `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF` -/
def H129932g : Edge H129932_E where
  e := fun L => ⟨(push true (push true (push false L))), ⟨false, 0, []⟩, .f⟩
  h := fun l => by simp [Conf.cfg, H129932_E, push_cells, pop_cells l, empty_cells]

def H129932s : Conf Role := ⟨⟨false, 0, []⟩, ⟨false, 0, []⟩, .a⟩

/-- The run counts `N` moves of the core. -/
def H129932leaps (N : Nat) : Bool :=
  match detour H129932g 10000 0 H129932s with
  | some (k, z) => play H129932g N N k z
  | none => false

theorem H129932leaps_sound {N : Nat} (h : H129932leaps N = true) : ∃ c, steps H129932 N (blankCfg St.A) = some c :=
  runs_of_play (e := H129932_e) (f2 := St.F) (by core_tac) H129932_end H129932g (n0 := 0) (d := ⟨blank, blank, St.A⟩) (c := ⟨blank, blank, .a⟩) (x := H129932s)
    (by simp [steps, step, H129932, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩
    (by simp [Conf.cfg, H129932s, push_cells, empty_cells]) h

/-- `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF` -/
def H51276g : Edge H51276_E where
  e := fun L => ⟨(pop L).2, push (pop L).1 (push true (push true (push true ⟨false, 0, []⟩))), .a⟩
  h := fun l => by simp [Conf.cfg, H51276_E, push_cells, pop_cells l, empty_cells]

def H51276s : Conf Role := ⟨⟨false, 0, []⟩, ⟨false, 0, []⟩, .a⟩

/-- The run counts `N` moves of the core. -/
def H51276leaps (N : Nat) : Bool :=
  match detour H51276g 10000 0 H51276s with
  | some (k, z) => play H51276g N N k z
  | none => false

theorem H51276leaps_sound {N : Nat} (h : H51276leaps N = true) : ∃ c, steps H51276 N (blankCfg St.A) = some c :=
  runs_of_play (e := H51276_e) (f2 := St.F) (by core_tac) H51276_end H51276g (n0 := 0) (d := ⟨blank, blank, St.A⟩) (c := ⟨blank, blank, .a⟩) (x := H51276s)
    (by simp [steps, step, H51276, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩
    (by simp [Conf.cfg, H51276s, push_cells, empty_cells]) h

/-- `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE` -/
def H111043g : Edge H111043_E where
  e := fun L => ⟨(push true (push true (push true L))), ⟨false, 0, []⟩, .f⟩
  h := fun l => by simp [Conf.cfg, H111043_E, push_cells, pop_cells l, empty_cells]

def H111043s : Conf Role := ⟨⟨false, 0, []⟩, ⟨false, 0, []⟩, .b⟩

/-- The run counts `N` moves of the core. -/
def H111043leaps (N : Nat) : Bool :=
  match detour H111043g 10000 0 H111043s with
  | some (k, z) => play H111043g N N k z
  | none => false

theorem H111043leaps_sound {N : Nat} (h : H111043leaps N = true) : ∃ c, steps H111043 N (blankCfg St.A) = some c :=
  runs_of_play (e := H111043_e) (f2 := St.E) (by core_tac) H111043_end H111043g (n0 := 0) (d := ⟨blank, blank, St.A⟩) (c := ⟨blank, blank, .b⟩) (x := H111043s)
    (by simp [steps, step, H111043, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩
    (by simp [Conf.cfg, H111043s, push_cells, empty_cells]) h

/-- `1RB0RA_1RC0RF_0RD1LE_0LE---_1LF1LE_1RA0LC` -/
def H28668g : Edge H28668_E where
  e := fun L => ⟨(pop L).2, push (pop L).1 (push false (push true (push false ⟨false, 0, []⟩))), .f⟩
  h := fun l => by simp [Conf.cfg, H28668_E, push_cells, pop_cells l, empty_cells]

def H28668s : Conf Role := ⟨⟨false, 0, []⟩, ⟨false, 0, []⟩, .b⟩

/-- The run counts `N` moves of the core. -/
def H28668leaps (N : Nat) : Bool :=
  match detour H28668g 10000 0 H28668s with
  | some (k, z) => play H28668g N N k z
  | none => false

theorem H28668leaps_sound {N : Nat} (h : H28668leaps N = true) : ∃ c, steps H28668 N (blankCfg St.A) = some c :=
  runs_of_play (e := H28668_e) (f2 := St.C) (by core_tac) H28668_end H28668g (n0 := 0) (d := ⟨blank, blank, St.A⟩) (c := ⟨blank, blank, .b⟩) (x := H28668s)
    (by simp [steps, step, H28668, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩
    (by simp [Conf.cfg, H28668s, push_cells, empty_cells]) h

end Leapt
