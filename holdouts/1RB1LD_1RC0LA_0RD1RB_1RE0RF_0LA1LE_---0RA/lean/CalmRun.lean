import CalmPair

/-!
# No halt in the first 2^27 and 2^25 steps, evaluated in Lean's kernel

Written by `py/calmrun.py`.  The run of the engine for the stopped table from blank tape in state B, 20,000 moves in 10
pieces of 2,000 moves each, every piece evaluated by the kernel (`decide +kernel`, 10 to 30 s a piece, no compiled code
in the proof).  `CalmLong.lean` goes
much further with compiled code and the faster engine.
-/

namespace CalmRun

open TM Calm Calm.Far

set_option maxRecDepth 100000

def n1 : Node :=
  ⟨[.bits [false, true, true, false], .run .D 0 2, .run .D 12 1, .run .D 5 1, .run .D 0 1, .run .D 3 1, .run .D 9 2,
    .run .D 8 1, .run .D 0 1, .run .D 6 6, .run .D 5 1, .run .D 0 2, .run .D 2 1, .run .D 3 7, .run .D 1 1, .run .D
    0 23, .bits [true]],
  [.bits [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, true, false]], .E⟩

theorem p1 : piece 2000 (start .B) n1 = true := by decide +kernel

def n2 : Node :=
  ⟨[.bits [true, false, true, true, true, true, false, false], .run .D 2 1, .run .D 22 1, .run .D 20 1, .run .D 6 1,
    .run .D 18 1, .run .D 17 1, .run .D 12 1, .run .D 15 3, .run .D 14 1, .run .D 0 1, .run .D 3 1, .run .D 12 7,
    .run .D 11 1, .run .D 0 1, .run .D 9 25, .run .D 8 1, .run .D 0 1, .run .D 3 1, .run .D 6 39, .run .D 5 1, .run
    .D 3 134, .run .D 1 1, .run .D 0 165, .bits [true]],
  [], .E'⟩

theorem p2 : piece 2000 n1 n2 = true := by decide +kernel

def n3 : Node :=
  ⟨[.bits [false, false], .run .D 2 1, .bits [true, false], .run .D 12 1, .bits [true, false], .run .D 26 1, .run .D
    23 1, .run .D 0 1, .run .D 2 1, .run .D 0 1, .run .D 21 4, .run .D 20 1, .run .D 0 1, .run .D 18 8, .run .D 17
    1, .run .D 15 23, .run .D 14 1, .run .D 12 39, .run .D 11 1, .run .D 9 119, .run .D 8 1, .run .D 0 2, .run .D 5
    1, .run .D 6 195, .run .D 5 1, .run .D 0 1, .run .D 3 613, .run .D 2 1, .run .D 0 1004, .bits [true]],
  [.bits ([true, true, false, true, false] ++ lrep 39 [true] ++ [false])], .E⟩

theorem p3 : piece 2000 n2 n3 = true := by decide +kernel

def n4 : Node :=
  ⟨[.bits [true], .run .D 1 1, .run .D 2 1, .run .D 11 1, .run .D 0 1, .run .D 3 1, .run .D 10 1, .run .D 0 1, .run
    .D 3 1, .run .D 29 1, .run .D 0 2, .run .D 26 1, .run .D 27 2, .run .D 26 1, .run .D 11 1, .run .D 24 5, .run .D
    23 1, .run .D 8 1, .run .D 21 18, .run .D 20 1, .run .D 0 1, .run .D 8 1, .run .D 18 28, .run .D 17 1, .run .D 0
    1, .run .D 3 1, .run .D 15 95, .run .D 13 1, .run .D 0 1, .run .D 3 1, .run .D 12 146, .run .D 11 1, .run .D 6
    1, .run .D 9 477, .run .D 8 1, .run .D 6 728, .run .D 5 1, .run .D 0 2, .run .D 2 1, .run .D 3 2433, .run .D 1
    1, .run .D 0 3579, .bits [true]],
  [.bits [true, false, false]], .A⟩

theorem p4 : piece 2000 n3 n4 = true := by decide +kernel

def n5 : Node :=
  ⟨[.bits (lrep 61 [true] ++ [false, false, true, false]), .run .D 0 1, .run .D 3 1, .run .D 40 1, .run .D 0 1, .run
    .D 36 1, .run .D 35 1, .run .D 0 1, .run .D 33 2, .run .D 31 1, .run .D 0 1, .run .D 9 1, .run .D 30 8, .run .D
    29 1, .run .D 6 1, .run .D 27 12, .run .D 26 1, .run .D 0 1, .run .D 3 1, .run .D 24 46, .run .D 23 1, .run .D
    21 67, .run .D 20 1, .run .D 0 1, .run .D 3 1, .run .D 17 1, .run .D 18 230, .run .D 17 1, .run .D 5 1, .run .D
    0 1, .run .D 15 343, .run .D 14 1, .run .D 0 1, .run .D 3 1, .run .D 12 1158, .run .D 11 1, .run .D 0 1, .run .D
    3 1, .run .D 8 1, .run .D 9 1712, .run .D 7 1, .run .D 6 5810, .run .D 5 1, .run .D 3 8561, .run .D 1 1, .run .D
    0 29007, .bits [true]],
  [.bits (lrep 41 [true] ++ [false])], .E⟩

theorem p5 : piece 2000 n4 n5 = true := by decide +kernel

def n6 : Node :=
  ⟨[.bits [false, true, true, true, true, true, true, true, true, false, false, true, false], .run .D 2 1, .run .D
    10 1, .run .D 0 2, .run .D 2 1, .run .D 7 1, .run .D 0 1, .run .D 3 1, .run .D 41 1, .run .D 0 1, .run .D 20 1,
    .run .D 39 2, .run .D 38 1, .run .D 0 2, .run .D 2 1, .run .D 36 4, .run .D 35 1, .run .D 0 1, .run .D 33 17,
    .run .D 32 1, .run .D 8 1, .run .D 30 25, .run .D 29 1, .run .D 5 1, .run .D 0 1, .run .D 27 88, .run .D 26 1,
    .run .D 24 130, .run .D 23 1, .run .D 21 441, .run .D 20 1, .run .D 0 2, .run .D 17 1, .run .D 18 654, .run .D
    17 1, .run .D 0 1, .run .D 15 2210, .run .D 14 1, .run .D 0 1, .run .D 12 3276, .run .D 11 1, .run .D 0 1, .run
    .D 5 1, .run .D 9 11054, .run .D 8 1, .run .D 0 2, .run .D 5 1, .run .D 6 16385, .run .D 5 1, .run .D 3 55297,
    .run .D 1 1, .run .D 0 81919, .bits [true]],
  [], .D'⟩

theorem p6 : piece 2000 n5 n6 = true := by decide +kernel

def n7 : Node :=
  ⟨[.bits [false, true, false], .run .D 51 1, .run .D 2 1, .run .D 0 1, .run .D 47 1, .run .D 45 1, .run .D 44 1,
    .run .D 0 1, .run .D 15 1, .run .D 42 2, .run .D 40 1, .run .D 0 1, .run .D 3 1, .run .D 39 10, .run .D 37 1,
    .run .D 36 15, .run .D 35 1, .run .D 33 53, .run .D 32 1, .run .D 0 1, .run .D 2 1, .run .D 0 1, .run .D 30 79,
    .run .D 29 1, .run .D 0 1, .run .D 2 1, .run .D 0 1, .run .D 3 1, .run .D 27 269, .run .D 26 1, .run .D 5 1,
    .run .D 24 400, .run .D 22 1, .run .D 0 1, .run .D 3 1, .run .D 21 1349, .run .D 19 1, .run .D 6 1, .run .D 18
    1999, .run .D 17 1, .run .D 15 6748, .run .D 14 1, .run .D 0 2, .run .D 11 1, .run .D 12 10003, .run .D 11 1,
    .run .D 9 33733, .run .D 8 1, .run .D 0 1, .run .D 3 1, .run .D 5 1, .run .D 6 50032, .run .D 5 1, .run .D 0 2,
    .run .D 2 1, .run .D 3 168647, .run .D 1 1, .run .D 0 250221, .bits [true]],
  [.bits [false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true,
    true, true, true, true, false]], .E⟩

theorem p7 : piece 2000 n6 n7 = true := by decide +kernel

def n8 : Node :=
  ⟨[.bits [true, true, true, true, false], .run .D 0 1, .run .D 2 1, .run .D 49 1, .bits [true, false], .run .D 6 1,
    .run .D 47 1, .run .D 0 1, .run .D 5 1, .run .D 45 5, .run .D 43 1, .run .D 0 1, .run .D 42 7, .run .D 41 1,
    .run .D 6 1, .run .D 39 25, .run .D 38 1, .run .D 0 1, .run .D 2 1, .run .D 0 1, .run .D 36 38, .run .D 35 1,
    .run .D 0 1, .run .D 9 1, .run .D 33 130, .run .D 32 1, .run .D 0 1, .run .D 2 1, .run .D 0 1, .run .D 30 195,
    .run .D 29 1, .run .D 11 1, .run .D 27 658, .run .D 25 1, .run .D 24 976, .run .D 23 1, .run .D 0 1, .run .D 9
    1, .run .D 21 3292, .run .D 20 1, .run .D 0 1, .run .D 3 1, .run .D 18 4886, .run .D 17 1, .run .D 0 1, .run .D
    2 1, .run .D 0 1, .run .D 15 16469, .run .D 13 1, .run .D 0 1, .run .D 3 1, .run .D 12 24436, .run .D 11 1, .run
    .D 0 2, .run .D 8 1, .run .D 9 82345, .run .D 8 1, .run .D 0 1, .run .D 6 122177, .run .D 4 1, .run .D 3 411754,
    .run .D 2 1, .run .D 0 610922, .bits [true]],
  [.bits (lrep 71 [true] ++ [false])], .B⟩

theorem p8 : piece 2000 n7 n8 = true := by decide +kernel

def n9 : Node :=
  ⟨[.bits [false, false], .run .D 2 1, .bits [true, false], .run .D 3 1, .bits [true, false], .run .D 56 1, .run .D
    11 1, .run .D 54 1, .run .D 53 1, .run .D 0 1, .run .D 3 1, .run .D 51 3, .run .D 50 1, .run .D 5 1, .run .D 0
    1, .run .D 48 12, .run .D 47 1, .run .D 45 18, .run .D 43 1, .run .D 42 62, .run .D 41 1, .run .D 8 1, .run .D
    39 92, .run .D 38 1, .run .D 0 2, .run .D 2 1, .run .D 36 313, .run .D 35 1, .run .D 11 1, .run .D 33 465, .run
    .D 32 1, .run .D 0 1, .run .D 5 1, .run .D 30 1570, .run .D 28 1, .run .D 0 1, .run .D 3 1, .run .D 27 2330,
    .run .D 26 1, .run .D 24 7852, .run .D 23 1, .run .D 0 2, .run .D 20 1, .run .D 21 11651, .run .D 20 1, .run .D
    0 1, .run .D 3 1, .run .D 17 1, .run .D 18 39263, .run .D 17 1, .run .D 5 1, .run .D 0 1, .run .D 15 58266, .run
    .D 14 1, .run .D 0 1, .run .D 12 196323, .run .D 10 1, .run .D 9 291323, .run .D 8 1, .run .D 0 1, .run .D 6
    981630, .run .D 5 1, .run .D 0 2, .run .D 2 1, .run .D 3 1456645, .run .D 1 1, .run .D 0 4908101, .bits [true]],
  [.bits ([true, false, true, true, false] ++ lrep 45 [true] ++ [false])], .F⟩

theorem p9 : piece 2000 n8 n9 = true := by decide +kernel

def n10 : Node :=
  ⟨[.bits [false, false], .run .D 3 1, .run .D 0 1, .run .D 63 1, .run .D 5 1, .run .D 0 1, .run .D 11 1, .run .D 59
    1, .run .D 0 1, .run .D 8 1, .run .D 57 2, .run .D 56 1, .run .D 54 6, .run .D 53 1, .run .D 0 1, .run .D 2 1,
    .run .D 0 1, .run .D 51 11, .run .D 49 1, .run .D 0 1, .run .D 9 1, .run .D 48 37, .run .D 47 1, .run .D 0 2,
    .run .D 2 1, .run .D 45 56, .run .D 44 1, .run .D 0 1, .run .D 42 191, .run .D 41 1, .run .D 0 2, .run .D 38 1,
    .run .D 39 283, .run .D 38 1, .run .D 6 1, .run .D 36 957, .run .D 35 1, .run .D 0 1, .run .D 2 1, .run .D 0 1,
    .run .D 33 1422, .run .D 32 1, .run .D 5 1, .run .D 0 1, .run .D 30 4792, .run .D 29 1, .run .D 0 2, .run .D 26
    1, .run .D 27 7111, .run .D 26 1, .run .D 5 1, .run .D 0 1, .run .D 24 23964, .run .D 22 1, .run .D 6 1, .run .D
    21 35563, .run .D 20 1, .run .D 18 119824, .run .D 17 1, .run .D 5 1, .run .D 0 1, .run .D 15 177818, .run .D 14
    1, .run .D 0 1, .run .D 3 1, .run .D 12 599127, .run .D 10 1, .run .D 9 889088, .run .D 8 1, .run .D 0 1, .run
    .D 3 1, .run .D 6 2995626, .run .D 5 1, .run .D 3 4445442, .run .D 1 1, .run .D 0 14978231, .bits [true]],
  [.bits [false, false, true, false, false]], .A⟩

theorem p10 : piece 2000 n9 n10 = true := by decide +kernel

theorem reached : ∃ T, TM.steps Calm.trans T (blankCfg .B) = some n10.cfg :=
  reach_piece p10 <|
  reach_piece p9 <|
  reach_piece p8 <|
  reach_piece p7 <|
  reach_piece p6 <|
  reach_piece p5 <|
  reach_piece p4 <|
  reach_piece p3 <|
  reach_piece p2 <|
  reach_piece p1 <| ⟨0, by rw [cfg_start]; rfl⟩

theorem deep10 : 2 ^ 27 ≤ deep n10.L := by
  apply of_decide_eq_true
  decide +kernel

/-- **No halt of `1RB0LE_0RC1RA_1RD0RF_0LE1LD_1RA1LC_---0RE` in the first 2^27 steps from blank tape.** -/
theorem first_lasts (t : Nat) (h : t ≤ 2 ^ 27) : ∃ c, TM.steps StepPairs.PairJ.transY t (blankCfg .A) = some c :=
  (CalmPair.pairJ (long_of_reach reached deep10)).1 t h

/-- **No halt of `1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE0RF` in the first 2^25 steps from blank tape.** -/
theorem second_lasts (t : Nat) (h : t ≤ 2 ^ 25) : ∃ c, TM.steps StepPairs.PairJ.transX t (blankCfg .A) = some c :=
  (CalmPair.pairJ (long_of_reach reached deep10)).2 t (by omega)

end CalmRun

#print axioms CalmRun.first_lasts
#print axioms CalmRun.second_lasts
