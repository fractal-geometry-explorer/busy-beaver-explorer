import Ckpt49669

/-! Checker moves 101–200 on the orbit of `S0`, evaluated by the kernel (one file per segment to
keep the kernel's memory small). -/

namespace H40361

set_option maxRecDepth 100000 in
theorem seg2 : moves 100 CB1 CS1 = some (CB2, CS2) := by decide +kernel

end H40361
