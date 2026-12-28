import Machine
import TM.BlockTable

/-!
# 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD: long runs on blocks of cells

The machine writes most of its tape once and moves on to the right, so the table run of `tools/lean/TM/BlockTable.lean` suits it: one visit
to a block of 16 cells is one lookup, and blocks far behind the head are forgotten.  The run is cut at ten places
(`Place1.lean` and so on), and each part between two places is checked by itself (`Part1.lean` and so on, by `check_long.sh`).
-/

namespace H180739

open TM

/-- The states by number, in the order of the table. -/
def num : Nat → St
  | 0 => .A
  | 1 => .B
  | 2 => .C
  | 3 => .D
  | 4 => .E
  | _ => .F

/-- The run from blank tape passes through `x` at step `x.n`. -/
abbrev At (x : BlockTable.X) : Prop := BlockTable.At trans 16 num .A x

theorem At.runs {x : BlockTable.X} (h : At x) {N : Nat} (hN : N ≤ x.n) : ∃ c, steps N init = some c :=
  BlockTable.At.runs h hN

/-- The start, with 4096 blank blocks written down on the left. -/
def place0 : BlockTable.X := BlockTable.start 0 4096

theorem at_start : At place0 := BlockTable.start_at (q := 0) (by decide) _

/-- `v` table visits lead from `x` to `y`. -/
def part (v : Nat) (x y : BlockTable.X) : Bool := (BlockTable.run trans 16 num 6 8192 v x).cut y.l.length = y

theorem At.part {v : Nat} {x y : BlockTable.X} (hx : At x) (h : part v x y = true) : At y :=
  BlockTable.part_ok 6 8192 v (of_decide_eq_true h) hx

end H180739
