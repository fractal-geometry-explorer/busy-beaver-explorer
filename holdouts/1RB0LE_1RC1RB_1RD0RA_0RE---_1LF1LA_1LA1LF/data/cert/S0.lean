import B0
import B15728640

namespace H58953

def H_0 : Nat := nat_file% "/home/user/certwork/data/h_0.bin" 16
def H2_0 : Nat := nat_file% "/home/user/certwork/data/h2_0.bin" 16
def par_0 : Par := { muT := 256, loX := 600, hiX := 1200, sLo := 2048, sChunk := 2048, blkSteps := 300, blkSweeps := 128, mu0 := 512, D := 524288, per := 131072, rnd := 65536 }

/-- List steps 0 to 15728640, evaluated by compiled code. -/
theorem seg_0 : segRun par_0 15728640 H_0 H2_0 B0 = some B15728640 := by native_decide

theorem reach_0 : Reach 15728640 (absP B0) (absP B15728640) := reach_seg _ _ _ _ _ _ seg_0

end H58953
