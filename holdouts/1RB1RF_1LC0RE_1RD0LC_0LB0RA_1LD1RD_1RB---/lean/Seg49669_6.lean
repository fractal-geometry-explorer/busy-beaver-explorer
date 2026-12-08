import Ckpt49669

/-! Checker moves 501–600 on the orbit of `S0`, evaluated by the kernel (one file per segment to
keep the kernel's memory small). -/

namespace H40361

set_option maxRecDepth 100000 in
theorem seg6 : moves 100 CB5 CS5 = some (CB6, CS6) := by decide +kernel

end H40361
