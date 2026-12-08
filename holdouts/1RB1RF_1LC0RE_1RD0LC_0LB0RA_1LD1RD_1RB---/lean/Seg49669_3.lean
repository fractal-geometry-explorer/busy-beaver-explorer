import Ckpt49669

/-! Checker moves 201–300 on the orbit of `S0`, evaluated by the kernel (one file per segment to
keep the kernel's memory small). -/

namespace H40361

set_option maxRecDepth 100000 in
theorem seg3 : moves 100 CB2 CS2 = some (CB3, CS3) := by decide +kernel

end H40361
