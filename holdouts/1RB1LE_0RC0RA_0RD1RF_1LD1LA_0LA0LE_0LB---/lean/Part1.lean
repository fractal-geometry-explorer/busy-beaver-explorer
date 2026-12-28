import w1944
open TM H103399 H103399.Fast
theorem part1 : Rch (At []) (At w1944) := run_ok (n := 1944) (by native_decide)
