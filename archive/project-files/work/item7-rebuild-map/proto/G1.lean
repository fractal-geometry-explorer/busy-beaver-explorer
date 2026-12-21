import WalkMapKit
example (t T D d W VB TQ V1 vv : Int)
  (e1 : W = 16 * vv + 4 - 32 * t^2) (e2 : VB = 3 * (t^5*4096) - 1) (e3 : TQ = t^7 * 8388608 - 3*(t^5*65536))
  (e4 : V1 = VB + t^5*16384*W - 1) (e5 : vv = T - D) (e6 : d = 4*D - 12) :
  16 * (t^5 * 16384 * (T * 16) - V1) = (d * 32 + 352) * (t^5*1024*32) + TQ + 32 := by grind
example (t T D d W VB TQ V1 vv : Int)
  (e1 : W + 32 * t^2 = 16 * vv + 4) (e2 : VB + 1 = 3 * (t^5*4096)) (e3 : TQ + 3*(t^5*65536) = t^7 * 8388608)
  (e4 : V1 + 1 = VB + t^5*16384*W) (e5 : vv + D = T) (e6 : 4 * D = d + 12) :
  16 * (t^5 * 16384 * (T * 16) - V1) = (d * 32 + 352) * (t^5*1024*32) + TQ + 32 := by grind
