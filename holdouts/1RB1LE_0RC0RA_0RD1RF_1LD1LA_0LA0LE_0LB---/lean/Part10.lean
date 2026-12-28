import w2752
open TM H103399 H103399.Fast
theorem part10 : Halts H103399.trans (At w2752) := last_ok (n := 21) (k := 1) (by native_decide)
