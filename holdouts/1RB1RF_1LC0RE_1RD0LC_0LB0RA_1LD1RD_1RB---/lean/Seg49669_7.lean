import Ckpt49669

/-! Checker moves 601–700 on the orbit of `S0`, evaluated by the kernel (one file per segment to
keep the kernel's memory small). -/

namespace H40361

set_option maxRecDepth 100000 in
theorem seg7 : moves 100 CB6 CS6 = some (CB7, CS7) := by decide +kernel

end H40361
