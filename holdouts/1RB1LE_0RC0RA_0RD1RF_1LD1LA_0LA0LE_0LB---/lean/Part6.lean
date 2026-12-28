import w2560
import w2640
open TM H103399 H103399.Fast
theorem part6 : Rch (At w2560) (At w2640) := run_ok (n := 80) (by native_decide)
