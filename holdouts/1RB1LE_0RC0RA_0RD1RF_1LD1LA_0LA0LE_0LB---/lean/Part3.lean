import w2116
import w2340
open TM H103399 H103399.Fast
theorem part3 : Rch (At w2116) (At w2340) := run_ok (n := 224) (by native_decide)
