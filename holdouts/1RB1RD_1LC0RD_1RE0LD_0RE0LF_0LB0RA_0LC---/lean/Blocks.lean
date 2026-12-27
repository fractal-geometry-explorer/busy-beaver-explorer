import Jump
import TM.MultiplierBlocks

/-!
# 1RB1RD_1LC0RD_1RE0LD_0RE0LF_0LB0RA_0LC---: the run on blocks of digits

An instance of `tools/lean/TM/MultiplierBlocks.lean`: a block of digits is one number, and a long row of `d` on top is followed on
two numbers.  `JumpDeep.lean` uses it for 10^1000 steps.
-/

namespace H149024.Jump

open TM TM.Multiplier

/-- The state after 47 steps, the stack as one block. -/
def b₀ : StB := ⟨.rd, [.dg 1 0], [1, 1]⟩

/-- If the program on blocks follows the run for `N` steps, the machine makes `N` steps from blank tape without a halt. -/
theorem runs_blocks {N : Nat} (size g : Nat) (h : followB true (table size) 1000000 N g b₀ 47 = true) :
    ∃ c, steps N init = some c :=
  followB_sound (s := b₀) rules twin (table_right size) g (Nat.le_refl 47) start h

/-- **No halt in the first 10^15 steps**, checked by Lean's kernel alone. -/
theorem blocks_kernel : ∃ c, steps (10 ^ 15) init = some c := runs_blocks 100 100000 (by decide +kernel)

/-- **No halt in the first 10^200 steps**, by evaluation (`native_decide`). -/
theorem blocks_native : ∃ c, steps (10 ^ 200) init = some c := runs_blocks 1000 1000000000 (by native_decide)

end H149024.Jump
