import w2340
import w2468
open TM H103399 H103399.Fast
theorem part4 : Rch (At w2340) (At w2468) := run_ok (n := 128) (by native_decide)
