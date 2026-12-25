import Jump
import TM.MultiplierUnits

/-!
# 1RB1RF_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---: the regular parts of a round, and a stack that leads to a halt

An instance of `tools/lean/TM/MultiplierUnits.lean`.
-/

namespace H27281.Units

open TM TM.Multiplier

/-- **The front of a word**: `(1010)^m 100` pushes `m` digits 0 and a `d`, with no visit to the stack. -/
theorem front (m : Nat) (l w : Tape) :
    steps (4 * m + 7) (rd .B l (tens m (app [true, false, false] w))) = some (rd .B (put .d (zsT m l)) w) :=
  Multiplier.front Jump.rules m l w

/-- **The end of a word**: each unit `000`, `100`, `110`, `010` pushes one `d`, after 1, 0, 2, 3 visits. -/
theorem read_unit (u : Unit3) {l l' : Tape} {c : Nat} (h : Vn trans .B .C u.visits l l' c) (w : Tape) :
    steps (u.cost + c) (rd .B l (app u.cells w)) = some (rd .B (put .d l') w) :=
  Multiplier.read_unit Jump.rules u h w

/-- **No halt while the end of a word is read**: from any stack, on any word of units followed by blank tape, the machine
never halts or it empties the stack on a word where the next letters are `100`, `000` or `110` (a halt needs `111`). -/
theorem blank_or (us : List Unit3) (l : Tape) :
    ¬ Halts trans (rd .B l (units us blank)) ∨ Lost trans .B .C (rd .B l (units us blank)) :=
  Multiplier.blank_or Jump.rules us l

/-- **From some stacks the machine does halt**, so a proof that it never halts from blank tape has to use what the run
does to its stack. -/
theorem halts_from : Halts trans (rd .B (toks [.o, .z, .o, .o, .o, .z]) blank) :=
  halts_of_goes (f := 60) (g := 5000) (k := 4) (s := ⟨.rd, [.o, .z, .o, .o, .o, .z], []⟩) Jump.rules Jump.twin (by decide +kernel)

end H27281.Units
