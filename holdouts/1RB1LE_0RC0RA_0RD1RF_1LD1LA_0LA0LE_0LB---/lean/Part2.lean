import w1944
import w2116
open TM H103399 H103399.Fast
theorem part2 : Rch (At w1944) (At w2116) := run_ok (n := 172) (by native_decide)
