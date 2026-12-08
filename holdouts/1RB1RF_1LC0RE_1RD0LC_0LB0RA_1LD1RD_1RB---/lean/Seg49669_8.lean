import Ckpt49669

/-! Checker moves 701–800 on the orbit of `S0`, evaluated by the kernel (one file per segment to
keep the kernel's memory small). -/

namespace H40361

set_option maxRecDepth 100000 in
theorem seg8 : moves 100 CB7 CS7 = some (CB8, CS8) := by decide +kernel

end H40361
