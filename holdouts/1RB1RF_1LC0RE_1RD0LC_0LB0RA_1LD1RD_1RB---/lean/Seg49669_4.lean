import Ckpt49669

/-! Checker moves 301–400 on the orbit of `S0`, evaluated by the kernel (one file per segment to
keep the kernel's memory small). -/

namespace H40361

set_option maxRecDepth 100000 in
theorem seg4 : moves 100 CB3 CS3 = some (CB4, CS4) := by decide +kernel

end H40361
