import Play
import Nine

/-!
# The nine machines, wall by wall: eight of them

Written by `py/walls.py` from `Nine.lean`.  Here are the programs, so that they can be compiled; `Walls1.lean` to `Walls8.lean` evaluate them.
-/

namespace WallNine

open TM Core Nine Walls

def ix : St → Nat | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- A machine makes `N` steps if its mirror image does. -/
theorem of_mir {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {q : Q} {N : Nat}
    (h : ∃ c, steps (mir δ) N (blankCfg q) = some c) : ∃ c, steps δ N (blankCfg q) = some c := by
  obtain ⟨c, hc⟩ := h
  have := steps_mir (mir δ) N (blankCfg q)
  rw [mirC_blank, mir_mir, hc] at this
  exact ⟨_, this⟩

/-- `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`: at least `N` steps counted. -/
def H5380walls (N : Nat) : Bool := decide (N ≤ play H5380 .E .C .D ix .A 200000 N)

theorem H5380walls_sound {N : Nat} (h : H5380walls N = true) : ∃ c, steps H5380 N (blankCfg St.A) = some c :=
  play_ok (s := St.F) (by constructor <;> rfl) (of_decide_eq_true h)

/-- `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA`: at least `N` steps counted. -/
def H144929walls (N : Nat) : Bool := decide (N ≤ play (mir H144929) .D .C .B ix .A 200000 N)

theorem H144929walls_sound {N : Nat} (h : H144929walls N = true) : ∃ c, steps H144929 N (blankCfg St.A) = some c :=
  of_mir (play_ok (s := St.E) (by constructor <;> rfl) (of_decide_eq_true h))

/-- `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD`: at least `N` steps counted. -/
def H78071walls (N : Nat) : Bool := decide (N ≤ play H78071 .E .D .C ix .A 200000 N)

theorem H78071walls_sound {N : Nat} (h : H78071walls N = true) : ∃ c, steps H78071 N (blankCfg St.A) = some c :=
  play_ok (s := St.F) (by constructor <;> rfl) (of_decide_eq_true h)

/-- `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---`: at least `N` steps counted. -/
def H25733walls (N : Nat) : Bool := decide (N ≤ play (mir H25733) .C .B .A ix .A 200000 N)

theorem H25733walls_sound {N : Nat} (h : H25733walls N = true) : ∃ c, steps H25733 N (blankCfg St.A) = some c :=
  of_mir (play_ok (s := St.D) (by constructor <;> rfl) (of_decide_eq_true h))

/-- `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF`: at least `N` steps counted. -/
def H173888walls (N : Nat) : Bool := decide (N ≤ play H173888 .F .D .E ix .A 200000 N)

theorem H173888walls_sound {N : Nat} (h : H173888walls N = true) : ∃ c, steps H173888 N (blankCfg St.A) = some c :=
  play_ok (s := St.A) (by constructor <;> rfl) (of_decide_eq_true h)

/-- `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF`: at least `N` steps counted. -/
def H129932walls (N : Nat) : Bool := decide (N ≤ play H129932 .B .A .F ix .A 200000 N)

theorem H129932walls_sound {N : Nat} (h : H129932walls N = true) : ∃ c, steps H129932 N (blankCfg St.A) = some c :=
  play_ok (s := St.C) (by constructor <;> rfl) (of_decide_eq_true h)

/-- `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF`: at least `N` steps counted. -/
def H51276walls (N : Nat) : Bool := decide (N ≤ play H51276 .B .A .F ix .A 200000 N)

theorem H51276walls_sound {N : Nat} (h : H51276walls N = true) : ∃ c, steps H51276 N (blankCfg St.A) = some c :=
  play_ok (s := St.C) (by constructor <;> rfl) (of_decide_eq_true h)

/-- `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE`: at least `N` steps counted. -/
def H111043walls (N : Nat) : Bool := decide (N ≤ play H111043 .A .F .E ix .A 200000 N)

theorem H111043walls_sound {N : Nat} (h : H111043walls N = true) : ∃ c, steps H111043 N (blankCfg St.A) = some c :=
  play_ok (s := St.B) (by constructor <;> rfl) (of_decide_eq_true h)

end WallNine
