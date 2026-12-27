import Tidy
import Nine

/-!
# The tidy signal in eight of the nine machines

Written by `py/tidy.py lean`.  For each machine: clean ground hands on both letters, each kind of wall is a tile in the phases
listed in `walls`, and there is a far end that takes the signal for ever.  So a row of such walls, however many and at whatever
distances, followed by that far end and blank tape, answers any number of periods (`…_tidy`).  All checked by Lean's kernel.
-/

namespace Tidy

open TM Core Nine

/-- Ground and walls (`11`, `111`, `00` on alternating ground) with the phase of the signal before and behind them. -/
def walls : List (List Bool × Nat × Nat) :=
  [([false, true], 0, 3),
   ([false, true], 1, 4),
   ([false, true], 2, 5),
   ([false, true], 3, 0),
   ([false, true], 4, 1),
   ([false, true], 5, 2),
   ([false, true, false, true, true], 0, 1),
   ([false, true, false, true, true], 4, 0),
   ([false, true, false, true, false, false, true], 0, 1),
   ([false, true, false, true, false, false, true], 5, 3),
   ([false, true, false, true, false, true, true], 1, 0),
   ([false, true, false, true, false, true, true], 3, 1),
   ([false, true, false, true, true, false, true], 0, 4),
   ([false, true, false, true, true, false, true], 4, 3),
   ([false, true, false, true, true, false, true], 5, 1),
   ([false, true, false, true, true, true, true], 1, 1)]

/-- `1RB1LD_1LC---_1RE0LD_1LC1LD_1RF0RE_1RA0RC`: the far end `01` grows by `010110101011010110101011` with each period begun at letter 0. -/
theorem H5380_ok : groundOk H5380 .E .C .D = true ∧ (walls.all fun w => tile H5380 .E .C .D w.2.1 w.2.2 w.1) = true
    ∧ tile H5380 .E .C .D 0 0 [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, false, true, true] = true ∧ endOk H5380 .E .C .D 0 60 [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, false, true, true] [false, true] = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem H5380_tidy {i : Nat} {W : List Bool} (hW : Row H5380 .E .C .D i 0 W) (k : Nat) :
    Seq H5380 .D (sigs .E .C i k) (rep k gr (app W (app [false, true] blank)))
      (app W (rep k [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, false, true, true] (app [false, true] blank))) :=
  tidy H5380_ok.1 hW H5380_ok.2.2.1 H5380_ok.2.2.2 k

/-- `1RB0RD_1RC1LE_1LD---_1RF0LE_1LD1LE_1RA0RF`: the far end `01` grows by `010110101011010110101011` with each period begun at letter 0. -/
theorem H173888_ok : groundOk H173888 .F .D .E = true ∧ (walls.all fun w => tile H173888 .F .D .E w.2.1 w.2.2 w.1) = true
    ∧ tile H173888 .F .D .E 0 0 [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, false, true, true] = true ∧ endOk H173888 .F .D .E 0 60 [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, false, true, true] [false, true] = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem H173888_tidy {i : Nat} {W : List Bool} (hW : Row H173888 .F .D .E i 0 W) (k : Nat) :
    Seq H173888 .E (sigs .F .D i k) (rep k gr (app W (app [false, true] blank)))
      (app W (rep k [false, true, false, true, true, false, true, false, true, false, true, true, false, true, false, true, true, false, true, false, true, false, true, true] (app [false, true] blank))) :=
  tidy H173888_ok.1 hW H173888_ok.2.2.1 H173888_ok.2.2.2 k

/-- `1RB0LF_1RC0RB_0RD0RA_1RE1LE_1RF---_1LA1LF`: the far end `blank` grows by `01011110101111` with each period begun at letter 1. -/
theorem H129932_ok : groundOk H129932 .B .A .F = true ∧ (walls.all fun w => tile H129932 .B .A .F w.2.1 w.2.2 w.1) = true
    ∧ tile H129932 .B .A .F 1 1 [false, true, false, true, true, true, true, false, true, false, true, true, true, true] = true ∧ endOk H129932 .B .A .F 1 60 [false, true, false, true, true, true, true, false, true, false, true, true, true, true] [] = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem H129932_tidy {i : Nat} {W : List Bool} (hW : Row H129932 .B .A .F i 1 W) (k : Nat) :
    Seq H129932 .F (sigs .B .A i k) (rep k gr (app W (app [] blank)))
      (app W (rep k [false, true, false, true, true, true, true, false, true, false, true, true, true, true] (app [] blank))) :=
  tidy H129932_ok.1 hW H129932_ok.2.2.1 H129932_ok.2.2.2 k

/-- `1RB1RA_1LC0RA_1LD0LC_0LE0LB_1LF1RF_1LA---`: the far end `blank` grows by `01011110101111` with each period begun at letter 1. -/
theorem H25733_ok : groundOk (mir H25733) .C .B .A = true ∧ (walls.all fun w => tile (mir H25733) .C .B .A w.2.1 w.2.2 w.1) = true
    ∧ tile (mir H25733) .C .B .A 1 1 [false, true, false, true, true, true, true, false, true, false, true, true, true, true] = true ∧ endOk (mir H25733) .C .B .A 1 60 [false, true, false, true, true, true, true, false, true, false, true, true, true, true] [] = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem H25733_tidy {i : Nat} {W : List Bool} (hW : Row (mir H25733) .C .B .A i 1 W) (k : Nat) :
    Seq (mir H25733) .A (sigs .C .B i k) (rep k gr (app W (app [] blank)))
      (app W (rep k [false, true, false, true, true, true, true, false, true, false, true, true, true, true] (app [] blank))) :=
  tidy H25733_ok.1 hW H25733_ok.2.2.1 H25733_ok.2.2.2 k

/-- `1RB0RA_1RC0RF_1RD1LE_1RE---_1LF1LE_1RA0LE`: the far end `blank` grows by `0101010101010101` with each period begun at letter 4. -/
theorem H111043_ok : groundOk H111043 .A .F .E = true ∧ (walls.all fun w => tile H111043 .A .F .E w.2.1 w.2.2 w.1) = true
    ∧ tile H111043 .A .F .E 4 4 [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] = true ∧ endOk H111043 .A .F .E 4 60 [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] [] = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem H111043_tidy {i : Nat} {W : List Bool} (hW : Row H111043 .A .F .E i 4 W) (k : Nat) :
    Seq H111043 .E (sigs .A .F i k) (rep k gr (app W (app [] blank)))
      (app W (rep k [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] (app [] blank))) :=
  tidy H111043_ok.1 hW H111043_ok.2.2.1 H111043_ok.2.2.2 k

/-- `1RB1LC_1RC---_1LD1LC_1RE0LC_1RF0RE_1RA0RD`: the far end `blank` grows by `0101010101010101` with each period begun at letter 4. -/
theorem H78071_ok : groundOk H78071 .E .D .C = true ∧ (walls.all fun w => tile H78071 .E .D .C w.2.1 w.2.2 w.1) = true
    ∧ tile H78071 .E .D .C 4 4 [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] = true ∧ endOk H78071 .E .D .C 4 60 [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] [] = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem H78071_tidy {i : Nat} {W : List Bool} (hW : Row H78071 .E .D .C i 4 W) (k : Nat) :
    Seq H78071 .C (sigs .E .D i k) (rep k gr (app W (app [] blank)))
      (app W (rep k [false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true] (app [] blank))) :=
  tidy H78071_ok.1 hW H78071_ok.2.2.1 H78071_ok.2.2.2 k

/-- `1RB0LF_1RC0RB_0RD0RA_1RE0LD_1LF---_1LA1LF`: the far end `010111` grows by `01010101010100101010110101` with each period begun at letter 0. -/
theorem H51276_ok : groundOk H51276 .B .A .F = true ∧ (walls.all fun w => tile H51276 .B .A .F w.2.1 w.2.2 w.1) = true
    ∧ tile H51276 .B .A .F 0 0 [false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, true, false, true, false, true] = true ∧ endOk H51276 .B .A .F 0 60 [false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, true, false, true, false, true] [false, true, false, true, true, true] = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem H51276_tidy {i : Nat} {W : List Bool} (hW : Row H51276 .B .A .F i 0 W) (k : Nat) :
    Seq H51276 .F (sigs .B .A i k) (rep k gr (app W (app [false, true, false, true, true, true] blank)))
      (app W (rep k [false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, true, false, true, false, true] (app [false, true, false, true, true, true] blank))) :=
  tidy H51276_ok.1 hW H51276_ok.2.2.1 H51276_ok.2.2.2 k

/-- `1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA`: the far end `010111` grows by `01010101010100101010110101` with each period begun at letter 0. -/
theorem H144929_ok : groundOk (mir H144929) .D .C .B = true ∧ (walls.all fun w => tile (mir H144929) .D .C .B w.2.1 w.2.2 w.1) = true
    ∧ tile (mir H144929) .D .C .B 0 0 [false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, true, false, true, false, true] = true ∧ endOk (mir H144929) .D .C .B 0 60 [false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, true, false, true, false, true] [false, true, false, true, true, true] = true := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem H144929_tidy {i : Nat} {W : List Bool} (hW : Row (mir H144929) .D .C .B i 0 W) (k : Nat) :
    Seq (mir H144929) .B (sigs .D .C i k) (rep k gr (app W (app [false, true, false, true, true, true] blank)))
      (app W (rep k [false, true, false, true, false, true, false, true, false, true, false, true, false, false, true, false, true, false, true, false, true, true, false, true, false, true] (app [false, true, false, true, true, true] blank))) :=
  tidy H144929_ok.1 hW H144929_ok.2.2.1 H144929_ok.2.2.2 k

end Tidy
