import w2720
import w2752
open TM H103399 H103399.Fast
theorem part9 : Rch (At w2720) (At w2752) := run_ok (n := 32) (by native_decide)
