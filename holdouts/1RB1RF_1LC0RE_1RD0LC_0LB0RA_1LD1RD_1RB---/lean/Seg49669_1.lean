import Ckpt49669

/-! Checker moves 1–100 on the orbit of `S0`, evaluated by the kernel (one file per segment to
keep the kernel's memory small). -/

namespace H40361

set_option maxRecDepth 100000 in
theorem seg1 : moves 100 B0 S0 = some (CB1, CS1) := by decide +kernel

end H40361
