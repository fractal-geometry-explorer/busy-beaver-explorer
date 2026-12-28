import w2468
import w2560
open TM H103399 H103399.Fast
theorem part5 : Rch (At w2468) (At w2560) := run_ok (n := 92) (by native_decide)
