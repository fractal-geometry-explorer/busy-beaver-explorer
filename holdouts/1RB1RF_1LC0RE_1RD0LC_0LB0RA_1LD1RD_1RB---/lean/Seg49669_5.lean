import Ckpt49669

/-! Checker moves 401–500 on the orbit of `S0`, evaluated by the kernel (one file per segment to
keep the kernel's memory small). -/

namespace H40361

set_option maxRecDepth 100000 in
theorem seg5 : moves 100 CB4 CS4 = some (CB5, CS5) := by decide +kernel

end H40361
