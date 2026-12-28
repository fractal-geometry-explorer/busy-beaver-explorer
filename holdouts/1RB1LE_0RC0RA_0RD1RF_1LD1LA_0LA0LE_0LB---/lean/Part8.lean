import w2688
import w2720
open TM H103399 H103399.Fast
theorem part8 : Rch (At w2688) (At w2720) := run_ok (n := 32) (by native_decide)
